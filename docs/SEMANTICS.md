# Reading conventions and semantic review

The [index](MANUSCRIPT.md) locates each result, subargument and calculation. The line ranges
are inclusive. They refer to the `qtkostka3.tex` source whose digest is stored in
[Manuscript.json](../Verification/Manuscript.json). The page numbers use a local typesetting of this TeX file without author blocks.

## The hook example

In the example in Section 2.2, lines 995 to 997, an exchange at position 3 must leave the last
digit zero. For a final pair of digits a and b the rule permits an integer j strictly greater
than the smaller digit and at most the larger. The new last digit is a+b-j.

| Word | Final pair | Permitted integers | Surviving choice |
|---|---|---|---|
| 1020 | 2, 0 | 1, 2 | 2 |
| 2010 | 1, 0 | 1 | 1 |
| 1200 and 2100 | 0, 0 | none | transposition only |

[ForcedLast](../Papers/QtKostka/ForcedLast.lean) proves both singleton sets in
`hook_forced_last`. The comparator test `printed_branch` retains its original API name.
It verifies both choices and rules out the alternative index 2 for 2010. The statements
in the example agree with these calculations.

The formal enumeration follows the exchange interval itself. The contributions sum to
13 + 12 = 25 in [HookCounts](../Papers/QtKostka/HookCounts.lean). The four selected
columns witness oddness in [HookWitness](../Papers/QtKostka/HookWitness.lean).

## Types and ranges

| Manuscript object | Lean convention and independent check |
|---|---|
| Partitions | `Nat.Partition n`. The length is the height of the first column. Row lengths come from `YoungDiagram.ofPartition`, with zero padding outside the shape. |
| Cells and words | Row zero is the bottom row. Rows are read in decreasing order, columns in increasing order. Ordinal i in print becomes value i-1 in `Fin n`. A filling in k letters is represented by a function `Fin n → Fin k`. |
| Content | Counts include all k letters. Weak compositions may have internal zeros and trailing zeros. A padded partition has enough letters and agrees on every position with its padded row vector. `padWord` is an equivalence. |
| Statistics | A descent compares the upper entry to the one below it. Bottom cells cannot be descents. The absent comparison endpoint has value n in zero-based coordinates. Consequently n minus the endpoint equals the printed tail length. The inversion correction uses the arm. The major index uses one plus the leg. |
| Standardization | Repeated occurrences are ordered by position. The opposite refinement reverses ties. The smallest and largest claims concern the specified order, including the extrema of descent sets. |
| Tableaux | Standard tableaux use permutations. Semistandard tableaux are weak along the row and strict up the column. The cocharge sums n-i over the printed descent indices. The two lists are ordered at fixed cocharge. `rankAt` starts at zero and `ranks_valid` proves every lookup is in bounds. |
| Parameters | The injection into the fraction field sends the two polynomial variables to q and t in that order. The nonnegative polynomial is unique. Evaluation at (1,1) uses this lift. The old convention substitutes the inverse of t and multiplies by the row moment power of t. |
| Filtration | Degree cutoffs that can be negative are integers. In particular degree minus one is empty. The complementary bound for the orthogonal space has an extra minus one. Tests on a fiber retain the vanishing conditions on other fibers. |
| Color arithmetic | For positive n the modulus is the least power of three greater than 2n. The empty extension uses three colors. The modulus lemma states its minimality only for positive n. Colors are finite residues. The two cyclic hits, the cost bound and the type of every column remain explicit. |
| Hecke actions | The defining roots are the field parameter and minus one. In characteristic two the sign is interpreted in the field. Left actions use the generator-fixing reversal when passing from a right action. The rank theorem uses the stipulated finite-dimensional module. |
| Empty inputs | The empty partition and word are included in the formulas. For positive n there is no word over zero letters. A small specialization can lose Schur coefficients. Recovering the entire degree-n vector from one alphabet uses at least n letters. |
| Infinite alphabets | A stable homogeneous symmetric function supplies all finite alphabets. The Cauchy specialization at a fixed series coefficient uses only the required initial factors. Coefficients are valid at every order. |

## Separate checks of the mathematical content

1. **Coordinates.** The [challenge](../comparator/Challenge.lean) defines the left side using
   finite complete symmetric polynomials, determinants, and power-sum tests. Neither HHL nor
   oddness occurs in `IsModified` or `IsColumn`. The existence and uniqueness statements prevent
   universal claims over an empty set of witnesses. The [proof](../QtKostka/AlgebraBridge.lean)
   identifies the functions with those of the stable library.
2. **Membership.** The parity witness is a finite set of allowed colored columns. List entries
   are counted with multiplicity. An auxiliary flag ordering can only permute earlier rows
   within the set subject to the zero requirement. The comparison proves exact equality of
   subsets of content words and equality separately on every joint fiber.
3. **Deletions.** `deletion_exact` verifies that each requested multiset is available.
   The implementation using an optional lookup has a default for totality. The index bound
   and `assigned_eq` exclude this branch. The exponent estimate is in the integers. These
   checks address the two possible truncations in the formula.
4. **All shapes and all words.** The equivalence records both statistics at once. For padded
   partition content the equivalence selects precisely the odd words at the preferred shape.
   Its order constraint applies within each matching class. The supplementary width-two Yamanouchi rule
   has an unrestricted size parameter. The separate assertion about equality of the two
   sets through size five is proved by finite exhaustive cases only in that range.
5. **Side results.** The original finite-field, first-position, splitting, sign-quotient and
   interpolation statements have separate guarded types. Alternate proofs of identities
   leave these entries in the index. The 38 type guards are listed in
   [QtKostkaBaseline](../Verification/QtKostkaBaseline.lean). The 13 comparator statements
   are a separate audit of the main formulas and constructions.

The literature table distinguishes the source's historical survey from the identities used as
mathematical inputs. It makes no claim to verify attribution, priority, or all the alternative
theories mentioned in that survey. The correspondence between an English mathematical
sentence and a formal type is a matter for review. The kernel certifies the formal type.
