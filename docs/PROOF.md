# A route through the proofs

The order here follows the dependencies of the argument. The [index](MANUSCRIPT.md) instead
follows the pages. The main library namespace is `LeanSF.QtKostka`.

## 1. Fix the left side independently

Use elementary generators for the stable algebra, and take the ordinary Schur basis of its
homogeneous part. The two plethystic substitutions multiply the positive power sums of
index r by the scalars 1 minus q to the r and 1 minus t to the r. The resulting supports lie
above the shape and its conjugate, respectively, in dominance order. Evaluation in the
single letter 1 fixes the scalar. The [normalized basis](../SymmetricFunctions/ModifiedMacdonaldBasis.lean)
exists independently of any enumeration. Its [Schur coordinate](../SymmetricFunctions/ModifiedKostka.lean)
is the left side of both formulas. In particular, a computation with the Hall inner product
extracts that same coordinate.

A second specification formulates the two support tests using ordinary polynomials in every
finite alphabet. The [algebra bridge](../QtKostka/AlgebraBridge.lean) uses injectivity in
degree n with n letters to prove uniqueness and then takes every specialization, including
zero letters. It proves both directions for the normalized function and its whole column.

## 2. Give the graded spaces coordinates

Evaluate polynomials at permutations of the diagram labels over the binary field extension.
The root has order the least power of three above twice the number of cells. This separates
the labels and gives the three-term relation on colors. First and last nonzero positions in
an ordered function space can be counted by dimension. Restricting to one descent fiber
requires a lift vanishing on earlier fibers. Numerical restriction alone would lose this
condition. Complementation reverses the comparison and exchanges the two filtrations.

The [Appendix A proofs](map/A.md) construct triangular interpolation polynomials for words.
The induction separates last letters, compares the two orders and interchanges neighboring
inverted pairs. The segment calculation bounds the degree loss when a letter is appended.
Specializing the comparison indices to cells gives separation in the filling order.
The proof library also constructs the global duality directly with products of vanishing
linear forms. These two arguments supply separate checks on the cutoff.

## 3. Count by the representation and by fillings

In the two operator models, verify the quadratic, distant-commutation and braid relations.
The finite type A algebra is the quotient by those relations. Its splitting and simple modules
are proved by a tableau matrix realization. The Specht multiplicity calculation applies to the
actual modules in the argument. Invariants for a block are exactly functions constant on the
refinements. The standardization order identifies the first of those refinements. Comparing
both dimension bounds gives the block basis and degree distribution.

The Frobenius characteristic of a graded layer has monomial coefficients given by dimensions
of these invariants. The ordinary Kostka numbers count semistandard tableaux. The
permutation-module calculation, the sign quotient and conjugation distinguish the two
Kostka counts. The resulting rank formula for the sorting product holds for an arbitrary
finite-dimensional module under the assumptions of Section 4. See [Section 4](map/04.md)
and [the start of Section 5](map/05.md).

## 4. Replace multiplicity by the original parity test

For each fixed descent set and degree, take the difference of two nested dimensions.
The lower and upper columns in the incidence table have their prescribed costs.
The sorting list records the leftmost fall and executes the exchanges in reverse order.
Both copies of an exchange and all admissible placements survive as separate list entries
until the parity test. The finite-field calculation identifies the two cyclic color hits.

The space obtained from the higher flags is exactly the required output space. Its last
positions correspond to first occurrences in the reversed order. Normalizing a final entry
and realizing it by columns yields the converse from positions to the parity witness.
Taking the set difference selects the precise degree. This proves
[the refined Schur rule](../Papers/QtKostka/RefinedSchur.lean), including symmetry.
In particular, the test can be evaluated on a single word with no input from a basis
coefficient. [The independent bridge](../QtKostka/WordBridge.lean) compares every incidence
entry and proves equality of the selected sets before taking cardinalities.

[SortedQuotient](../Papers/QtKostka/SortedQuotient.lean) identifies the basis before the
equal-letter relations are imposed. [ExchangePolynomial](../Papers/QtKostka/ExchangePolynomial.lean)
proves the iterated opposite product on independent variables before evaluation and
before any pair is discarded. [Manuscript](../Papers/QtKostka/Manuscript.lean) collects the
swap-closed cancellation in Lemma 3.8, Claim 5.4.1, the three sorting ranks and both
choices of the earlier word in Lemma A.10.

## 5. Identify the two-parameter sum

Group the unrestricted filling polynomial by descent set and degree. The refinement supplies
a stable symmetric function, so the two support conditions can be checked on the actual
sum. Signed alphabets give two cancellation arguments for the q and t conditions. The
normalization follows by using one letter. Uniqueness now gives the
[Haglund-Haiman-Loehr identity](../Papers/QtKostka/HHL.lean). For the combinatorial origin
of the signed-alphabet argument see [Haglund, Haiman and Loehr, Section 5](https://arxiv.org/pdf/math/0409538#page=11).

Taking the Schur coordinate gives [Theorem 1.1](../Papers/QtKostka/OddFormula.lean).
Form the same monomial sum with natural coefficients. Its image under the faithful
embedding is exactly the coordinate, yielding Corollary 1.2 and a well-defined evaluation
at (1,1). The [old normalization](../Papers/QtKostka/OriginalNormalization.lean) uses a
separate bound on the exponent of t.

## 6. Recover the tableaux

The degree distribution, ordinary Kostka expansion and principal specialization compare
the cocharge and degree counts. Formal series are tested coefficient by coefficient with a
degree-dependent bound. The deletion recursion works in decreasing lexicographic order of
shapes. Every earlier multiplicity fits and the residual multiset counts the exact odd words.
At each cocharge, order the tableaux by reading word and the descent sets by binary word.
The sizes coincide, so each index has an entry. All repetitions are retained.

Within each joint fiber, match the preferred pairs and remaining pairs in order.
[The bijection](../Papers/QtKostka/TableauBijection.lean) works for any weak composition,
and for padded partition content it selects the odd words exactly at the preferred shape.
The unique diagonal semistandard tableau leaves one standard tableau. The matched filling
identifies the two exponents and proves the shift bound, giving
[Theorem 1.11](../Papers/QtKostka/TableauFormula.lean).

For the separate width-two result the suffix cancellation is proved at fixed statistics.
Its historical source is [Haglund, Haiman and Loehr, Section 9](https://arxiv.org/pdf/math/0409538#page=19).
The accompanying small-shape comparison is a separate finite result.
