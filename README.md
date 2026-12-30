# Erdős Problem 859: Positive Natural Density of Divisor-Sum Sets

## 1. Overview & Original Problem
For each natural number $t$, the divisor-sum set $\mathrm{DivisorSumSet}(t)$ consists of all natural numbers $n$ such that $t$ can be written as a sum of distinct positive divisors of $n$. Erdős Problem 859 asks whether the natural density $d_t$ of $\mathrm{DivisorSumSet}(t)$ satisfies $d_t \sim c_1 / (\log t)^{c_2}$ for some constants $c_1, c_2 > 0$.

This repository formalizes the textbook sanity check `Erdos859.erdos_859.variants.positive_density`: for every $t \in \mathbb{N}$, $\mathrm{DivisorSumSet}(t)$ has strictly positive natural density.

## 2. Formalized Statement(s)
Target declaration adapted verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/396d968fe715ffe591a5a9f56aee64d9e98fbf2f/FormalConjectures/ErdosProblems/859.lean) (commit `396d968fe715ffe591a5a9f56aee64d9e98fbf2f`):

- `Erdos859.erdos_859.variants.positive_density (t : ℕ) : (DivisorSumSet t).HasPosDensity`

Supporting definitions (`Set.partialDensity`, `Set.HasDensity`, `Set.HasPosDensity`, and `Erdos859.DivisorSumSet`) are copied verbatim from upstream `FormalConjecturesForMathlib/Data/Set/Density.lean` and `FormalConjectures/ErdosProblems/859.lean`.

## 3. Upstream Alignment Status
| Declaration | Upstream Location | Status | Notes |
| --- | --- | --- | --- |
| `Erdos859.erdos_859.variants.positive_density` | `FormalConjectures/ErdosProblems/859.lean` @ `396d968fe715ffe591a5a9f56aee64d9e98fbf2f` | `EXACT` | Identical declaration signature and definitions (`pp.all` checked between `Challenge.lean` and `Solution.lean`). |

## 4. Scope & Conditionality
- **Scope**: Complete, unconditional proof of the textbook variant `Erdos859.erdos_859.variants.positive_density` (`0` `sorry` in `Solution.lean`; `Challenge.lean` intentionally retains the `sorry` placeholder for comparator statement verification). Does not prove the open main conjecture `erdos_859` or Erdős's upper/lower bounds `erdos_859.variants.erdos_upper_lower_bounds`.
- **Axioms**: Only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## 5. Mathematical Sources & Related Formalizations
- **Problem Reference**: [erdosproblems.com/859](https://www.erdosproblems.com/859)
- **Upstream Statement**: `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/859.lean` (commit `396d968fe715ffe591a5a9f56aee64d9e98fbf2f`).
- **Related Formalizations**: None known for `Erdos859.erdos_859.variants.positive_density` at commit `396d968fe715ffe591a5a9f56aee64d9e98fbf2f`. (Note: the separate repository `dumbjack/erdos-859-divisor-sum-density-lean` targets `erdos_859.variants.erdos_upper_lower_bounds`, a distinct declaration.)

## 6. Proof Strategy
The proof in `Solution.lean` is completely elementary:
1. **`exists_subset_Icc_sum_eq`**: Every $t \in \mathbb{N}$ is the sum of a subset of $\{1, \dots, t\}$ ($\emptyset$ for $t = 0$, $\{t\}$ for $t > 0$).
2. **Periodic characterization for $n \ge 1$**: Let $S = \{s \subseteq \{1, \dots, t\} \mid \sum_{i \in s} i = t\}$, let $K = \{\operatorname{lcm}(s) \mid s \in S\}$ (nonempty, every $k \in K$ satisfies $k > 0$), and let $L = \operatorname{lcm}(K) > 0$. For every $n \neq 0$, $n \in \mathrm{DivisorSumSet}(t) \iff \exists k \in K, k \mid n$.
3. **`hasDensity_periodic`**: Since $P(n) := (\exists k \in K, k \mid n)$ is periodic modulo $L$, its natural density exists and equals $|R|/L$, where $R = \{r < L \mid P(r)\}$. Because $0 \in R$, we have $|R|/L > 0$.
4. **`hasDensity_of_eq_pos`**: Agreement with $P$ on all $n \ge 1$ changes the partial density at $N \ge 1$ by at most $1/N \to 0$, so $\mathrm{DivisorSumSet}(t)$ has the same positive rational density $|R|/L$.

## 7. Repository Structure
- `Challenge.lean` — target statement and verbatim upstream definitions (`sorry` placeholder for comparator).
- `Solution.lean` — self-contained proof (`0` `sorry`, `module` visibility, zero warnings).
- `comparator.json` — comparator configuration (`challenge_module`, `solution_module`, `theorem_names`, `permitted_axioms`, `enable_nanoda`).
- `formalization.yaml` — Palomar metadata and disclosure.
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` — pinned Lean 4 / Mathlib configuration.
- `.github/workflows/palomar-preflight.yml` — official Palomar preflight workflow.

## 8. Reproduction
- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

```bash
lake build Challenge Solution
```

## 9. Verification Status
- `lake build Challenge Solution`: succeeds with 0 errors and 0 warnings in `Solution.lean`.
- Local pre-publish verification (`verify_before_publish.py`): checks `module`, axioms, `sorry`/`admit`, `pp.all` alignment, `comparator.json`, `formalization.yaml`, and `README.md`.
- Official Palomar Preflight (`.github/workflows/palomar-preflight.yml`): executed after push.

## 10. Attribution & AI Disclosure
Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction.

## 11. License
Apache-2.0 (see `LICENSE`).
