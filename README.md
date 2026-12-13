# Rainbow quota thresholds on loose chains of triangles

[Full paper (PDF)](PAPER.pdf) · [Proof in Markdown](PAPER.md) · [中文成果说明](README.zh-CN.md) · [Theorem map](CLAIMS.md) · [Lean statements](verification/statements.txt) · [Prior work](PRIORITY.md) · [Verification log](verification/check.txt)

**Seven triangles preserve the order. Eight lower it.** More generally, the upper bound has an exponent tending to one as the fixed chain length increases.

![The seven junctions of a chain of eight triangles are marked in red](chain.svg)

The graph $T_m$ consists of the triangles on $2i,2i+1,2i+2$ for $0\le i<m$. All edges of a rainbow copy have pairwise different colours, including edges in different triangles. The copy need not be induced.

Use [Wu and Yan, Definition 1.3 and Question 1.5](https://arxiv.org/pdf/2309.05606v1#page=2). With $k$ positive, $g(H,k)$ is the least starting order $N$ such that for each $n\ge N$, every ordered vector of $k$ nonnegative integers summing to $\binom n2$ occurs as the colour counts of some edge colouring of $K_n$ avoiding a rainbow $H$. Labels of count zero are allowed. We prove existence of a finite least start.

## Results

For every fixed integer $r\ge 2$, simultaneously for all $m\ge 2r$ and $k\ge 1$,

$$
g(T_m,k) \le (16r+11)\,k^{1+1/(2r+1)}.
$$

[The construction](Rainbow/Recursive.lean#L11) chooses a single realization **before** the length $m\ge 2r$. [The threshold theorem](Rainbow/Recursive.lean#L29) gives the bound on the least start. [The exponent lemma](Rainbow/Recursive.lean#L48) proves convergence of the surplus to zero.

| Fixed chain | Bound | Status |
|---|---|---|
| $T_4,T_5$ | $\Theta(k^{6/5})$ | [Earlier four](https://github.com/QingCaiA/rainbow-loose-paths/tree/a0b620428e1d7535c18b69866ccc5b30df1cf04c) and [five](https://github.com/QingCaiA/rainbow-long-chains/tree/0877003a3e5f5ca456f42eb518d28d2305a2a0be) |
| $T_6$ | $\Theta(k^{8/7})$ | [Earlier six](https://github.com/QingCaiA/rainbow-long-chains/blob/0877003a3e5f5ca456f42eb518d28d2305a2a0be/Rainbow/Orders.lean#L124) |
| $T_7$ | **$\Theta(k^{8/7})$** | [seven_order](Rainbow/Critical.lean#L77), new lower bound |
| $T_8$ | **$\Theta(k^{10/9})$** | [eight_order](Rainbow/Critical.lean#L112), matching bounds |
| $T_9$ | $\le 75k^{10/9}$ | [Upper only](Rainbow/Recursive.lean#L54) |
| $T_{10},T_{11}$ | $\le 91k^{12/11}$ | [Upper only](Rainbow/Recursive.lean#L60) |

[Strict comparisons](Rainbow/Critical.lean#L137) hold with every fixed multiplier for all sufficiently large integer $k$. In particular the eight-triangle threshold grows faster than linearly, slower than the seven-triangle one, and faster than every threshold from ten onwards, uniformly over those lengths. The work leaves the lower bounds at nine and beyond open. The sequence of upper bounds alone does not give infinitely many distinct growth rates.

## Proof idea

In the upper construction, every junction of a rainbow chain must be a hub. Removing the two ends of the junction interval forces the remaining interval into a smaller prefix. After $r-2$ removals two consecutive edges must spend the same global colour. The prefix widths are rounded powers and adjacent widths may coincide. Payments for all the widths work for arbitrary labels and counts.

![Two removals at eight triangles](trim.svg)

In the lower construction, choose four groups of labels before seeing any colouring. [Every realization](Rainbow/Witnesses.lean) must have a rainbow copy. At eight, a graph of robust connections among vertices would need four auxiliary colours but admits only three. At seven, the smallest group supplies one common vertex. Its exclusion list makes a two-colouring possible on a set where three colours would be needed. The paper proves the counting and concatenation lemmas, including the conditions on all exclusion budgets.

## Verification

Use Lean 4.19.0, Git and Python 3.10 or later. The [toolchain](lean-toolchain) fixes Lean commit 6caaee842e94. The [manifest](lake-manifest.json) pins nine packages including mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. In a fresh checkout with elan, run

~~~sh
lake exe cache get Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Data.Finset.Card Mathlib.Data.Finset.Max Mathlib.Data.Finset.Prod Mathlib.Data.Finset.Range Mathlib.Data.Finset.Union Mathlib.Data.Fintype.Basic Mathlib.Data.Fintype.Card Mathlib.Data.Nat.Choose.Basic Mathlib.Data.Nat.Find Mathlib.Data.Nat.Log Mathlib.Data.Nat.Sqrt Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
python verify.py
python experiments.py
~~~

For already built dependencies, skip the download and use the directory containing the nine package checkouts. Add the flag below to regenerate the verification transcript.

~~~sh
python verify.py --packages PATH_TO_PACKAGES --record
~~~

1. [verify.py](verify.py) checks source reachability, named theorem coverage, external package revisions and tracked changes. It compiles all 139 project modules into an empty temporary directory, one at a time, with warnings as errors. It checks input hashes again at the end.
2. [Audit.lean](Audit.lean) checks 508 named public theorems and lemmas, prints their individual axiom dependencies, prints the main definitions, theorems and proof terms, and collects all transitive axioms of every project declaration. Only propext, Quot.sound and Classical.choice occur.
3. [Replay.lean](Replay.lean) builds a new kernel environment containing only external imports and replays 2,439 distinct declarations including 1,987 theorem declarations. Four duplicate generated theorems have identical statements and proof terms. The [transcript](verification/check.txt) includes the inputs and their SHA-256 hashes.
4. [experiments.py](experiments.py) checks integer ledgers, small geometric instances, and large witness arithmetic. [Finite outputs](verification/examples.txt) are independent of the proof. No experimental result is read by Lean.

[Expanded.lean](verification/Expanded.lean) is an optional additional check of the four central statements. Each type ascription uses local formulas for adjacency, injection, edge counts and colour uniqueness. It adds no project declarations. With the same pinned dependencies, run the following in a fresh checkout to compare with the [expanded transcript](verification/expanded.txt). The main verification script uses a temporary directory and does not leave a persistent Lake build.

~~~sh
lake build Rainbow
lake env lean -j1 -DwarningAsError=true verification/Expanded.lean
~~~

[Provenance and licences](NOTICE.md) · [Upstream checksums](verification/upstream.tsv). QingCaiA, 13 December 2026. OpenAI Codex contributed to research, proof development, Lean formalization, verification, experiments, literature searches, writing and figures. No claim of global priority or independent peer review. Code under MIT, text and figures under CC BY 4.0.
