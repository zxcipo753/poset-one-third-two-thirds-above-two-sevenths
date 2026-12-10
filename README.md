# A balance bound above 2/7 for finite posets

**Qian Peng** (corresponding author) and **Peiwei Wu** · December 10, 2026

For a finite poset $P$, choose a linear extension $L$ uniformly. If $P$ is not a total order, some pair $x,y$ satisfies

$$
\min\{\Pr(x<_L y),\Pr(y<_L x)\}>\frac{28581}{100000}>\frac{2}{7}.
$$

The excess over $2/7$ is $67/700000$. Kislitsyn's conjectured universal bound is $1/3$.

The proof follows the displacement of expected ranks along the majority order. A reversal across three positions leads to a family of shuffles indexed by Young diagrams. The heights of these diagrams count both orders of a candidate pair. Positive association on ideals before a contracted block controls how often the same candidate occurs.

[Read the paper](paper/main.pdf) · [LaTeX source](paper/main.tex)

## Reproduce the finite comparisons

Run from the repository root using Python 3.9 or later with assertions enabled.

    OMP_NUM_THREADS=1 python3 -B verify.py

The verifier uses Python's standard library and exact rational arithmetic. It checks all 70 Young diagrams in the four-by-four square and the two exponential bounds. For each of $1429/5000$ and $28581/100000$, it checks the scalar and crossing inequalities, 900 one-dimensional enclosures, the cutoff at $9/10$, and 256 closed squares of side $3/80$ in Case C. Each square uses the single-pair estimate and five linear bounds. A successful run ends with `PASS`.

The manuscript proves the structural lemmas and the induction for posets of arbitrary finite size. Its final section gives the formulas evaluated by the [verifier](verify.py).

## Build and check the files

    tectonic --keep-logs paper/main.tex

To verify the distributed files against the SHA-256 manifest, run `shasum -a 256 -c SHA256SUMS.txt` from the repository root.

## Authors

- Qian Peng, corresponding author. [Email](mailto:qianpeng@student.unimelb.edu.au) · [ORCID 0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485)
- Peiwei Wu. [ORCID 0009-0008-3096-1669](https://orcid.org/0009-0008-3096-1669)

The manuscript is licensed under CC BY 4.0 and the verification code under the MIT License. [License terms](LICENSE)
