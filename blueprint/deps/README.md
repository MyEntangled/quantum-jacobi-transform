# The dependency graph of the blueprint

We compute the commands `\uses{...}` of the blueprint from the Lean proofs, so that the arrows of the dependency graph are the real dependencies of the Lean code. The files in this folder are the following.

| File | Contents |
|---|---|
| `uses.py` | reads the chapters and writes `nodes.tsv` (command `extract`), and writes the commands `\uses` into the chapters (command `insert`) |
| `Deps.lean` | a Lean program that reads `nodes.tsv` and writes `deps.tsv` and `ranges.tsv` |
| `make_docs.py` | writes the web pages with the Lean source, to which the Lean links of the web version lead |
| `nodes.tsv` | for each node of the blueprint: its label, its kind and its Lean declarations (from `\lean{...}`) |
| `deps.tsv` | for each node: the nodes that its Lean statement uses, and the further nodes that its Lean proof uses |
| `ranges.tsv` | for each Lean declaration of the blueprint: its module and its first and last line |

## How to compute the graph again

Run these commands from the root of the Lean project, after `lake build`:

```
python3 blueprint/deps/uses.py extract
lake env lean blueprint/deps/Deps.lean
python3 blueprint/deps/uses.py insert
```

Then build the blueprint again (`leanblueprint pdf` and `leanblueprint web`), and run `python3 blueprint/deps/make_docs.py` for the pages with the Lean source.

## The rules

* A node uses another node if one of its Lean declarations refers to a declaration of the other node. It also uses the other node if it refers to it through declarations of the library `Jacobi` that belong to no node of the blueprint. We do not follow declarations of Mathlib.
* For a theorem, the statement is its type and the proof is its value. For a definition, both its type and its value count as the statement, so a definition has no proof. For an inductive type, its constructors also count as the statement.
* If a Lean name of the blueprint does not exist, `Deps.lean` stops with an error. So this step also checks every name in the commands `\lean{...}`.
* A proof in the blueprint belongs to the statement just before it, or to the statement that its command `\proves{...}` names.
* The command `insert` replaces the commands `\uses` of all nodes with Lean declarations, in their statements and in their proofs. A node without Lean declarations keeps the commands `\uses` that we wrote by hand. In this repository, these are the nodes `thm:meb`, `lem:joint`, `lem:meb-linear` and `cor:gates-b`, which belong to the Fourier transform of Mele, Eisert and Bittel and to Corollary 2 (b). For a statement, it leaves out a node if another node of the same list already uses that node, directly or indirectly. For a proof, it also leaves out the nodes that the statement uses. The command stops with an error if the graph has a cycle.
* In the drawing of the graph, leanblueprint leaves out every arrow from A to B for which the graph already has a longer path from A to B.
