# A group of voters can manipulate the Banks set

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24952782.svg)](https://doi.org/10.5281/zenodo.24952782)

0xAttrition, 2026

One voter can't get a better Banks set by lying. A group of voters can.

## The result

An odd number of voters each rank the candidates, without ties. Candidate a beats b if most voters rank a above b. The Banks set is a standard way to pick the winners from these results: a candidate is in it if they are at the top of a transitive chain that cannot be extended.

There is an election where a group of voters can lie together so that every one of them strictly prefers every new winner to every honest winner.

[One voter can't do this](https://github.com/0xAttrition/banks-kelly-strategyproof), and neither can a group with identical rankings. Among the tournament solutions in Table 3.2 of the Handbook of Computational Social Choice, Banks is the only one where the two answers differ:

| | One voter | Group |
|---|---|---|
| Top cycle, uncovered set, minimal covering set, bipartisan set | can't | can't |
| Copeland, Slater, Markov, minimal extending set, tournament equilibrium set | can | can |
| Banks | can't | can |

"Can't" is in the sense of Kelly's extension (1977), where you prefer set Y to set X if they differ and every candidate in Y is at least as good for you as every candidate in X.

Brandt (2011) showed that a group can manipulate the Banks set when voters may be indifferent between candidates. That argument needs the ties. We found no earlier proof for strict rankings (December 2026).

The proof shows that such an election exists, but doesn't give one you could write down. The one it builds has more candidates than there are atoms in the observable universe. We don't know how small an example can be.

## Proof idea

Build two tournaments T and T' on the same candidates, split into X and Y.

1. In T the Banks set is inside X. In T' it is inside Y.
2. Whenever someone in X beats someone in Y in T, they still do in T'.
3. Every liar ranks all of Y above all of X. By 2, each result that has to change can be changed by one liar who swaps two neighbours in their ranking. The other voters are chosen so that every result is decided by one vote.

The work is in 1 and 2. They use random tournaments, where all chains are short, and a gadget that keeps any given tournament out of the Banks set. The paper has the details.

`Challenge.lean` has the definitions and the theorems. `Solution.lean` has the proofs.

## Build

Needs Lean 4.36.0 and Mathlib v4.36.0.

```bash
lake exe cache get
lake build
```

The proof uses only Lean's three standard axioms. `Challenge.lean` contains `sorry` on purpose, since it only states the theorems.

The proof and the Lean code were found with AI (Claude Opus 5.5), and audited with a second model (Gemini 4 Neon).

## References

- J. S. Banks. Sophisticated voting outcomes and agenda control. Social Choice and Welfare 1 (1985), 295–306.
- J. S. Kelly. Strategy-proofness and social choice functions without singlevaluedness. Econometrica 45 (1977), 439–446.
- F. Brandt. Group-strategyproof irresolute social choice functions. IJCAI 2011, 79–84.
- F. Brandt. Set-monotonicity implies Kelly-strategyproofness. Social Choice and Welfare 45 (2015), 793–804.
- F. Brandt, M. Brill, P. Harrenstein. Tournament solutions. Handbook of Computational Social Choice, chapter 3. Cambridge University Press, 2016.
- 0xAttrition. The Banks set is Kelly-strategyproof. Zenodo, 2026. [10.5281/zenodo.24946981](https://doi.org/10.5281/zenodo.24946981)

## Citation

```bibtex
@misc{0xAttrition2026group,
  author    = {0xAttrition},
  title     = {A Group of Voters Can Manipulate the Banks Set},
  month     = dec,
  year      = 2026,
  publisher = {Zenodo},
  version   = {1.0},
  doi       = {10.5281/zenodo.24952782},
  url       = {https://doi.org/10.5281/zenodo.24952782}
}
```
