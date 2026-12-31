"""Fill in the commands \\uses of the blueprint from the Lean proofs.

  python3 blueprint/deps/uses.py extract   # writes blueprint/deps/nodes.tsv from the chapters
  lake env lean blueprint/deps/Deps.lean     # writes blueprint/deps/deps.tsv and ranges.tsv
  python3 blueprint/deps/uses.py insert    # writes the commands \\uses into the chapters

Run the commands from the root of the project. The command insert replaces the lines with \\uses of the nodes that have
Lean declarations (and of their proofs). It leaves out redundant arrows: see the function reduce. A node without Lean
declarations keeps the lines with \\uses that we wrote by hand.
"""
import os, re, sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
SRC = os.path.join(ROOT, 'src')
DEPS = os.path.join(ROOT, 'deps')
ENVS = ('definition', 'lemma', 'theorem', 'proposition', 'corollary')
BEGIN = re.compile(r'\\begin\{(' + '|'.join(ENVS) + r'|proof)\}')


def chapter_files():
    content = open(os.path.join(SRC, 'content.tex')).read()
    return [os.path.join(SRC, m + '.tex') for m in re.findall(r'^\\input\{([^}]+)\}', content, re.M)]


def blocks(text):
    """The environments of the text: (kind, start, end), where end is the index after \\end{kind}."""
    out = []
    for m in BEGIN.finditer(text):
        kind = m.group(1)
        end = text.index('\\end{' + kind + '}', m.end()) + len('\\end{' + kind + '}')
        out.append((kind, m.start(), end))
    return out


def label_of(body):
    m = re.search(r'\\label\{([^}]+)\}', body)
    return m.group(1) if m else None


def decls_of(body):
    m = re.search(r'\\lean\{([^}]+)\}', body)
    return [d.strip() for d in m.group(1).split(',')] if m else []


def extract():
    rows = []
    for f in chapter_files():
        text = open(f).read()
        for kind, a, b in blocks(text):
            if kind == 'proof':
                continue
            body = text[a:b]
            label, decls = label_of(body), decls_of(body)
            if label and decls:
                rows.append('\t'.join([label, 'definition' if kind == 'definition' else 'result', ','.join(decls)]))
    open(os.path.join(DEPS, 'nodes.tsv'), 'w').write('\n'.join(rows) + '\n')
    print(len(rows), 'nodes')


def check_acyclic(stmt, proof):
    """Stop with an error if the graph has a cycle, for example if two nodes use each other."""
    state = {}

    def visit(v, path):
        if state.get(v) == 1:
            sys.exit('cycle in the graph: ' + ' -> '.join(path[path.index(v):] + [v]))
        if state.get(v) == 2:
            return
        state[v] = 1
        for u in stmt.get(v, []) + proof.get(v, []):
            visit(u, path + [v])
        state[v] = 2

    for v in stmt:
        visit(v, [])


def reduce(stmt, proof):
    """Leave out redundant arrows. A statement keeps the nodes that it uses, except those that another node in its own
    list already uses. A proof leaves out the nodes that the statement uses, and every node that is used by another
    node of the statement or of the proof."""
    succ = {}
    for v in stmt:
        for u in set(stmt[v]) | set(proof[v]):
            succ.setdefault(u, set()).add(v)
    memo = {}

    def reach(u):  # all nodes reachable from u by a path of length >= 1
        if u not in memo:
            r = set()
            for w in succ.get(u, ()):
                r.add(w)
                r |= reach(w)
            memo[u] = r
        return memo[u]

    s2, p2 = {}, {}
    for v in stmt:
        s2[v] = [u for u in stmt[v] if not any(w != u and w in reach(u) for w in stmt[v])]
        preds = set(stmt[v]) | set(proof[v])
        p2[v] = [u for u in proof[v] if u not in stmt[v] and not any(w != u and w in reach(u) for w in preds)]
    return s2, p2


def insert():
    stmt, proof = {}, {}
    for line in open(os.path.join(DEPS, 'deps.tsv')):
        if not line.strip():
            continue
        label, s, p = (line.rstrip('\n').split('\t') + ['', ''])[:3]
        stmt[label] = [x for x in s.split(',') if x]
        proof[label] = [x for x in p.split(',') if x]
    lean_nodes = set(stmt)
    n0 = sum(len(stmt[v]) + len(proof[v]) for v in stmt)
    check_acyclic(stmt, proof)
    stmt, proof = reduce(stmt, proof)
    n1 = sum(len(stmt[v]) + len(proof[v]) for v in stmt)
    for f in chapter_files():
        text = open(f).read()
        out, pos, last = [], 0, None
        for kind, a, b in blocks(text):
            body = text[a:b]
            if kind == 'proof':
                m = re.search(r'\\proves\{([^}]+)\}', body)
                node = m.group(1) if m else last
                uses = proof.get(node, [])
            else:
                node = last = label_of(body)
                uses = stmt.get(node, [])
            if node in lean_nodes:
                body = re.sub(r'^[ \t]*\\uses\{[^}]*\}[ \t]*\n', '', body, flags=re.M)
                if uses:
                    i = body.index('\\leanok') + len('\\leanok')
                    body = body[:i] + '\n\\uses{' + ', '.join(uses) + '}' + body[i:]
            out.append(text[pos:a])
            out.append(body)
            pos = b
        out.append(text[pos:])
        open(f, 'w').write(''.join(out))
    print('arrows from Lean:', n0, 'after leaving out the redundant ones:', n1)


if __name__ == '__main__':
    {'extract': extract, 'insert': insert}[sys.argv[1]]()
