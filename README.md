# A balance bound above 2/7 for finite posets

**Qian Peng** (corresponding author) and **Peiwei Wu** · December 11, 2026

For a finite poset $P$, choose a linear extension $L$ uniformly. If $P$ is not a total order, some pair $x,y$ satisfies

$$
\min\{\Pr(x<_L y),\Pr(y<_L x)\}>\frac{28581}{100000}>\frac{2}{7}.
$$

The excess over $2/7$ is $67/700000$. Kislitsyn's conjectured universal bound is $1/3$.

The proof follows the displacement of expected ranks along the majority order. A reversal across three positions leads to a family of shuffles indexed by Young diagrams. The heights of these diagrams count both orders of a candidate pair. Positive association on ideals before a contracted block controls how often the same candidate occurs.

[Read the paper](paper/main.pdf) · [LaTeX source](paper/main.tex)

## Reproduce the finite comparisons

Run from the repository root using Python 3.9 or later:

    OMP_NUM_THREADS=1 python3 -I -B verify.py

The verifier uses Python's standard library and exact rational arithmetic (and produces identical results under `-O`). It checks all 70 Young diagrams in the four-by-four square and the two exponential bounds. For each of $1429/5000$ and $28581/100000$, it checks the scalar and crossing inequalities, 900 one-dimensional enclosures, the cutoff at $9/10$, and 256 closed squares of side $3/80$ in Case C. Each square uses the single-pair estimate and five linear bounds. A successful run ends with `PASS`.

The manuscript proves the structural lemmas and the induction for posets of arbitrary finite size. Its final section gives the formulas evaluated by the [verifier](verify.py).

## Lean 4 formalization

The `lean/` directory contains a 14-module, 8,884-line Lean 4.35.0 formalization (`PosetBalance`) with zero `sorry`, zero custom axioms, and zero `native_decide`, audited by [lean/check_lean.py](lean/check_lean.py) (see [lean/audit_report.json](lean/audit_report.json)):

- **Unconditional verification**: all 70 Young diagrams in $4\times 4$, $\exp(1)<11/4$ and $\exp(2)<9$, all 900 intervals lifted to all real $s\in[0,9/10)$ and all 256 Case C squares lifted to all real $(s_1,s_2)\in[0,3/5]^2$ for both $1429/5000$ and $28581/100000$, the finite distributive-lattice FKG inequality, and the Section 3 stable-sorting bijection.
- **End-to-end main theorems**: `final_main_theorem_28581`, `final_main_theorem_1429`, and `final_main_theorem_two_sevenths` formalize every combinatorial, algebraic, crossing, and propagation step of Sections 1–7, explicitly parameterized on the four classical 1973–1986 order-polytope propositions in `ClassicalOrderPolytopeFacts` (Lemmas 1.1, 2.1(1), 2.2, and Kahn–Saks log-concavity).
- **Multi-kernel replay**: all audited targets depend solely on `[propext, Classical.choice, Quot.sound]` and pass `lake --wfail build PosetBalance`, `leanchecker`, `leanchecker-paranoid`, `leanchecker --fresh`, and the independent Rust kernel `nanoda_bin` (21,229 declarations checked with zero errors).

To re-run the Lean audit from `lean/`:

    LEAN_NUM_THREADS=1 python3 check_lean.py --fresh --threads 2

## Build and check the files

    tectonic --keep-logs paper/main.tex

To verify the distributed files against the SHA-256 manifest, run `shasum -a 256 -c SHA256SUMS.txt` from the repository root.

## Authors

- Qian Peng, corresponding author. [Email](mailto:qianpeng@student.unimelb.edu.au) · [ORCID 0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485)
- Peiwei Wu. [ORCID 0009-0008-3096-1669](https://orcid.org/0009-0008-3096-1669)

The manuscript is licensed under CC BY 4.0 and the verification code under the MIT License. [License terms](LICENSE)
