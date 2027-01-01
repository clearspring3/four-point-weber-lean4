# Directional cocoercivity for four unit vectors

**The answer to [Paradox's MathOverflow question 516643](https://mathoverflow.net/questions/516643) is yes.** The proof covers the closed interval in every finite dimension, including zero resultant. To our knowledge this is the first complete proof. The priority assessment reflects public searches on 1 January 2027.

Let $x_1,\ldots,x_4$ be unit vectors whose convex hull contains the origin. Put $v=\sum_i x_i$ and assume $sv\ne 2x_i$ for every $s\in[0,1]$ and every $i$. Then for every $t\in[0,1]$,

$$
\left\|\sum_{i=1}^4\frac{2x_i-tv}{\|2x_i-tv\|}-(1-t)v\right\|\le t\|v\|.
$$

[Mathematical proof](Proof.md) | [Lean theorem](WeberDirectional.lean) | [Verification record](Verification.txt)

## How the proof works

The individual inverse distances can grow arbitrarily large. We control their combined effect by centering the four vectors at half their sum. Opposite edges then have equal inner products. Complementary convex weights give a kernel relation for the resulting Gram matrix and restrict which inner products can be positive. Sorting and scaling the four distances reduces the remaining estimates to polynomial inequalities. Lean checks the integer certificates for these inequalities.

## Verification

The declaration `Mathoverflow516643.directional_bound` matches [Formal Conjectures PR 13268](https://github.com/google-deepmind/formal-conjectures/pull/13268). Its statement was adapted for a standalone project by changing imports and removing classification tags. The original statement is credited to the Formal Conjectures Authors under Apache-2.0. The contribution here is the proof. This repository is independent of Google DeepMind.

With Elan, Git and Python installed, run the following in the repository root.

```sh
lake exe cache get
lake build Solution
lake env lean Audit.lean
lake build Challenge
```

Use `lake env python build_lean.py` for a sequential build of the 54 proof modules on memory-constrained machines. Large certificates can require over 12 GB of memory. The reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The only intentional placeholder is the statement in `Challenge.lean`. The solution does not import that file.

A separate exact arithmetic check uses `python -m pip install -r requirements.txt` and `python check.py`. The Lean proof does not depend on Python.

## Earlier work

* [Paradox](https://math.stackexchange.com/questions/5153729) posed the question and supplied the equivalent norm formulation.
* [Omega](https://github.com/the-omega-institute/trureturing/issues/29127) reported the antipodal case and limitations of a Hessian approach.
* [FlareZ123/sniper](https://github.com/FlareZ123/sniper/tree/45f5eec7cb99ce77184f13448005e822bca3db9c/problems/four-point-fermat-weber-cocoercivity) reports the general range through $t=2/3$, the endpoint and several restricted families.
* Ranbaixin proved the [endpoint and a terminal interval](https://github.com/Ranbaixin/four-point-weber), including the useful opposite-edge symmetry, and studied [near-antipodal configurations](https://github.com/Ranbaixin/lean-m516643-c0318e28) and a [three-forward condition](https://github.com/Ranbaixin/lean-m516643-270a8758).

## Authorship and review

Chapman Voris (@clearspring3) directed the project. OpenAI Codex developed the mathematical argument, searched for certificates, wrote the Lean proofs and prepared the exposition. Verification is computational and self-assessed. Independent review is welcome.

Licensed under [Apache-2.0](LICENSE).
