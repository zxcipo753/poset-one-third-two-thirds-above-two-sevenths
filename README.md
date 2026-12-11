# A balance bound above 2/7 for finite posets

**Qian Peng** (corresponding author) and **Peiwei Wu** · December 11, 2026

For a finite poset $P$, choose a linear extension $L$ uniformly. If $P$ is not a total order, some pair $x,y$ satisfies

$$
\min\{\Pr(x<_L y),\Pr(y<_L x)\}>\frac{28581}{100000}>\frac{2}{7}.
$$

The excess over $2/7$ is $67/700000$. Kislitsyn's conjectured universal bound is $1/3$.

The proof follows the displacement of expected ranks along the majority order. A reversal across three positions leads to a family of shuffles indexed by Young diagrams. The heights of these diagrams count both orders of a candidate pair. Positive association on ideals before a contracted block controls how often the same candidate occurs. Appendix A gives self-contained, measure-free proofs of all four classical order-polytope inputs via adjacent swaps, discrete grid FKG, difference-constraint grid limits, constant-kernel hyperbolic chamber Hessians, and Bernstein tails.

[Read the paper](paper/main.pdf) · [LaTeX source](paper/main.tex)

## Reproduce the finite comparisons

Run from the repository root using Python 3.9 or later:

    OMP_NUM_THREADS=1 python3 -I -B verify.py

The verifier uses Python's standard library and exact rational arithmetic (zero `ast.Assert` nodes; byte-identical output under `-O`). It checks all 70 Young diagrams in the four-by-four square and the two exponential bounds. For each of $1429/5000$ and $28581/100000$, it checks the scalar and crossing inequalities, 900 one-dimensional enclosures, the cutoff at $9/10$, and 256 closed squares of side $3/80$ in Case C. Each square uses the single-pair estimate and five linear bounds. A successful run ends with `PASS`.

## Complete zero-hypothesis Lean 4 formalization

The `lean/` directory contains a **24-module, 20,865-line Lean 4.35.0 formalization** (`PosetBalance`) with zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `MeasureTheory` imports, and **zero remaining external `Prop` hypotheses**, audited by [lean/check_lean.py](lean/check_lean.py) (see [lean/audit_report.json](lean/audit_report.json)):

- **Complete discharge of all four order-polytope inputs (`ClassicalOrderPolytopeFacts`)**: `IdealEndpoints.lean`, `IdealLastMono.lean`, `RoundedMidpoint.lean`, `DiffGraphVolume.lean`, `DiffGraphChambers.lean`, `HyperbolicSignature.lean`, `ChamberHyperbolic.lean`, `KahnSaksLogConcave.lean`, and `OrderPolytopeGap.lean` prove all four classical order-polytope facts from scratch without `MeasureTheory`.
- **Literal zero-hypothesis unconditional main theorems**: `final_unconditional_28581`, `final_unconditional_1429`, and `final_unconditional_two_sevenths` prove the balance bounds directly for every finite non-total order `P`, locked definitionally by `rfl` via `lock_unconditional_28581_unfolded` and `lock_unconditional_two_sevenths_unfolded` in `PosetBalance.Audit` against `BalanceBoundStmt` in `SpecGate.lean`.
- **Four-kernel verification**: all 30 audited targets depend solely on `[propext, Classical.choice, Quot.sound]` and pass `lake --wfail build PosetBalance`, `leanchecker`, `leanchecker-paranoid`, `leanchecker --fresh`, and the independent Rust kernel `nanoda_bin` (**44,629 declarations checked with zero errors**; 42,772 exported declarations).

To re-run the Lean audit from `lean/`:

    LEAN_NUM_THREADS=1 python3 check_lean.py --fresh --threads 2

## Build and check the files

    tectonic -X compile paper/main.tex

To verify the distributed files against the SHA-256 manifest, run `shasum -a 256 -c SHA256SUMS.txt` from the repository root.

## Authors

- Qian Peng, corresponding author. [Email](mailto:qianpeng@student.unimelb.edu.au) · [ORCID 0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485)
- Peiwei Wu. [ORCID 0009-0008-3096-1669](https://orcid.org/0009-0008-3096-1669)

The manuscript is licensed under CC BY 4.0 and the verification code under the MIT License. [License terms](LICENSE)
