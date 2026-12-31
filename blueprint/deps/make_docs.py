"""Write web pages that show the Lean source of each declaration of the blueprint.

  python3 blueprint/deps/make_docs.py

Run it from the root of the project, after plastex (leanblueprint web) and after Deps.lean, which writes
blueprint/deps/ranges.tsv. The links "Lean" of the blueprint point to blueprint/web/docs/find.html (see \\dochome in
web.tex), which opens the source file at the lines of the declaration. With doc-gen4, \\dochome would point to its
pages instead.
"""
import html, json, os

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..')
WEB = os.path.join(ROOT, 'blueprint', 'web', 'docs')

CSS = """body { font-family: sans-serif; margin: 0; }
header { padding: .6em 1em; background: #f3f3f3; border-bottom: 1px solid #ddd; }
pre { margin: 0; padding: .5em 0; font-size: 13px; line-height: 1.35; }
.line { display: block; padding-right: 1em; }
.line.hl { background: #fff3c4; }
.ln { display: inline-block; width: 4.5em; color: #999; text-align: right; padding-right: 1em; text-decoration: none; }
"""

FIND = """<!DOCTYPE html>
<html><head><meta charset="utf-8"><title>Lean declaration</title></head>
<body><p id="msg">Looking for the declaration ...</p>
<script>
const map = %s;
function go() {
  const h = decodeURIComponent(location.hash);
  const i = h.indexOf('#doc/');
  const name = i >= 0 ? h.slice(i + 5) : h.replace(/^#/, '');
  if (map[name]) { location.replace(map[name]); }
  else { document.getElementById('msg').textContent = 'Unknown declaration: ' + name; }
}
go();
window.addEventListener('hashchange', go);
</script></body></html>
"""

PAGE = """<!DOCTYPE html>
<html><head><meta charset="utf-8"><title>%(title)s</title><link rel="stylesheet" href="%(css)s"></head>
<body><header><b>%(title)s</b></header>
<pre>%(lines)s</pre>
<script>
function mark() {
  document.querySelectorAll('.hl').forEach(e => e.classList.remove('hl'));
  const m = location.hash.match(/^#L(\\d+)(?:-L(\\d+))?$/);
  if (!m) return;
  const a = +m[1], b = m[2] ? +m[2] : a;
  for (let n = a; n <= b; n++) { const e = document.getElementById('L' + n); if (e) e.classList.add('hl'); }
  const e = document.getElementById('L' + a); if (e) e.scrollIntoView();
}
mark();
window.addEventListener('hashchange', mark);
</script></body></html>
"""


def source_path(module):
    return module.replace('.', '/') + '.lean'


def main():
    rows = [line.rstrip('\n').split('\t') for line in open(os.path.join(ROOT, 'blueprint', 'deps', 'ranges.tsv'))
            if line.strip()]
    os.makedirs(os.path.join(WEB, 'src'), exist_ok=True)
    open(os.path.join(WEB, 'style.css'), 'w').write(CSS)
    target, modules = {}, set()
    for name, module, l1, l2 in rows:
        modules.add(module)
        target[name] = 'src/%s.html#L%s-L%s' % (module, l1, l2)
    for module in sorted(modules):
        rel = source_path(module)
        text = open(os.path.join(ROOT, rel), encoding='utf-8').read().split('\n')
        lines = ''.join('<span class="line" id="L%d"><a class="ln" href="#L%d">%d</a>%s</span>'
                        % (n, n, n, html.escape(t)) for n, t in enumerate(text, 1))
        page = PAGE % {'title': html.escape(rel), 'css': '../style.css', 'lines': lines}
        open(os.path.join(WEB, 'src', module + '.html'), 'w', encoding='utf-8').write(page)
    open(os.path.join(WEB, 'find.html'), 'w', encoding='utf-8').write(FIND % json.dumps(target, ensure_ascii=False))
    print(len(target), 'declarations in', len(modules), 'files')


if __name__ == '__main__':
    main()
