module

public import SymmetricFunctions.Core.Algebra
public import SymmetricFunctions.Core.Macdonald
public import Papers.QtKostka.RefinementSums
public import Papers.QtKostka.FlagIncidence
public import Papers.QtKostka.HookTermBounds
public import Papers.QtKostka.ColorClasses
public import Papers.QtKostka.FlagRowOrder
public import Papers.QtKostka.LabelEndpoints
public import Papers.QtKostka.MonomialKostka
public import Papers.QtKostka.ListPairing
public import Papers.QtKostka.OriginalNormalization
public import Papers.QtKostka.ReplacementBand
public import Papers.QtKostka.LastBefore
public import Papers.QtKostka.PrefixTests
public import Papers.QtKostka.LetterUpdate
public import Papers.QtKostka.AppendCounts
public import Papers.QtKostka.DescentInterval
public import Papers.QtKostka.InitialPartition
public import Papers.QtKostka.TableauRises
public import Papers.QtKostka.MatchingCases
public import Papers.QtKostka.PrincipalCoefficient
public import Papers.QtKostka.SpechtFiltration
public import Papers.QtKostka.OrbitInduction
public import Papers.QtKostka.ExchangeSupport
public import Papers.QtKostka.HeckeCriteria
public import Papers.QtKostka.ConsecutivePositions
public import Papers.QtKostka.LiftImages
public import Papers.QtKostka.RefinementPairs
public import Papers.QtKostka.ColorTest
public import Papers.QtKostka.FiberQuotientTest
public import Papers.QtKostka.RowStandard
public import Papers.QtKostka.FiberThreshold
public import Papers.QtKostka.SumSignQuotients
public import Papers.QtKostka.HeckeSplitting
public import Papers.QtKostka.ColorFrobenius
public import Papers.QtKostka.SmallYamanouchi
public import Papers.QtKostka.UpperCertificate
public import Papers.QtKostka.NarrowFormula
public import Papers.QtKostka.SquareCounterexample
public import Papers.QtKostka.FiveAssignment
public import Papers.QtKostka.HookFigure
public import Papers.QtKostka.HookWords
public import Papers.QtKostka.StableSeries
public import Papers.QtKostka.SignedSupport
public import Papers.QtKostka.FillingNormalization
public import Papers.QtKostka.TableauAssignment
public import Papers.QtKostka.SpechtDecomposition
public import Papers.QtKostka.TableauSimple
public import Papers.QtKostka.KostkaOrder
public import Papers.QtKostka.TableauSurjective
public import Papers.QtKostka.SemistandardCount
public import Papers.QtKostka.PermutationRank
public import Papers.QtKostka.ColumnLower
public import Papers.QtKostka.WordUniqueness
public import Papers.QtKostka.WordReciprocity
public import Papers.QtKostka.OddRank
public import Papers.QtKostka.PartitionSorting
public import Papers.QtKostka.SortingRank
public import Papers.QtKostka.GradedCount
public import Papers.QtKostka.AdmissibleExample
public import Papers.QtKostka.ContentComplement
public import Papers.QtKostka.FirstRefinement
public import Papers.QtKostka.ParameterExchange
public import Papers.QtKostka.OrbitBasis
public import Papers.QtKostka.ExchangePairing
public import Papers.QtKostka.ColorParity
public import Papers.QtKostka.Coordinates
public import Papers.QtKostka.Standardization
public import Papers.QtKostka.FiberSwitch
public import Papers.QtKostka.FiberDuality
public import Papers.QtKostka.AppendForms
public import Papers.QtKostka.WordDiagonal
public import Papers.QtKostka.WordBasis
public import Papers.QtKostka.Interchange
public import Papers.QtKostka.WordInterpolation
public import Papers.QtKostka.SegmentValue
public import Papers.QtKostka.EarlierWords
public import Papers.QtKostka.WordDegree
public import Papers.QtKostka.Separating
public import Papers.QtKostka.FirstDegree
public import Papers.QtKostka.ExampleDiagonal
public import Papers.QtKostka.HeckeActions
public import Papers.QtKostka.RefinementValues
public import Papers.QtKostka.InvariantExact
public import Papers.QtKostka.FirstInvariant
public import Papers.QtKostka.BlockBasis
public import Papers.QtKostka.DegreeDistribution
public import Papers.QtKostka.Annihilator
public import Papers.QtKostka.IncidenceParity
public import Papers.QtKostka.HigherFlags
public import Papers.QtKostka.OutputValues
public import Papers.QtKostka.IncreasingBlocks
public import Papers.QtKostka.Frobenius
public import Papers.QtKostka.RefinedStable
public import Papers.QtKostka.SpechtSign
public import Papers.QtKostka.UniversalSorting
public import Papers.QtKostka.RankDifference
public import Papers.QtKostka.RefinedSchur
public import Papers.QtKostka.CochargeOdd
public import Papers.QtKostka.TableauLists
public import Papers.QtKostka.TableauBijection
public import Papers.QtKostka.OddFormula
public import Papers.QtKostka.TableauFormula
public import Papers.QtKostka.ExchangePolynomial
public import Papers.QtKostka.SortedQuotient
public import Papers.QtKostka.Manuscript

/-!
# Modified Kostka polynomial results

The field uses the actual quotient by the trinomial. Positions are computed
in the given linear order. The complement is relative to the entire finite
index type, with no choice of an auxiliary order.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FunctionSpace Module

/-- Lemma 3.1 with the defining minimality of the modulus included. -/
def ColorFieldLemma : Prop :=
  ∀ n : ℕ, 0 < n →
    2 * n < colorModulus n ∧
    (∀ a : ℕ, 2 * n < 3 ^ a → colorModulus n ≤ 3 ^ a) ∧
    colorModulus n = 3 * colorBlock n ∧
    IsField (ColorField n) ∧ orderOf (tau n) = colorModulus n

/-- The color field and the order of its generator for every positive size. -/
theorem colorFieldLemma : ColorFieldLemma := by
  intro n hn
  exact ⟨twice_lt_colorModulus n, fun _ ha => colorModulus_min hn ha,
    colorModulus_eq n, colorField_and_order n⟩

/-- Lemma 3.3, for all vector subspaces over an arbitrary field.
The two position sets are subsets of the given finite ordered type. -/
def FirstPositionsLemma : Prop :=
  ∀ {K A : Type*} [Field K] [Fintype A] [LinearOrder A] (U V : Submodule K (A → K)),
    U ≤ V →
      (firstPositions V).card = finrank K V ∧
      (lastPositions V).card = finrank K V ∧
      firstPositions U ⊆ firstPositions V ∧
      lastPositions U ⊆ lastPositions V ∧
      lastPositions (orthogonal V) = (firstPositions V)ᶜ

/-- Both cardinalities, both inclusions, and the equality for the orthogonal complement. -/
theorem firstPositionsLemma : FirstPositionsLemma := by
  intro K A _ _ _ U V h
  exact ⟨card_firstPositions V, card_lastPositions V, firstPositions_mono h,
    lastPositions_mono h, lastPositions_orthogonal V⟩

end LeanSF.QtKostka
