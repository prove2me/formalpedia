-- Prove2me | Theorems.hex_dd.hex_12.Thm_GRHReadable_New_Selmer_nonempty_characterRows
-- name    : GRHReadable.New.Selmer.nonempty_characterRows
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:12:05.689601+00:00
-- url     : https://prove2.me/theorems/dd123507-e683-5260-8ff4-654e5a768271
-- title:
--   GRHReadable.New.Selmer.nonempty_characterRows: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Matrix.GRHReadable.Polynomial.GRHReadable.New.Selmer`, with `open GRHReadable`, `open _root_.IsDiscreteValuationRing _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Submodule _root_.GRHReadable.Polynomial _root_.Polynomial _root_.MonoidAlgebra _root_.GRHReadable.Finset _root_.Finset _root_.Sum _root_.CompleteLattice`, `open _root_.Finsupp (linearCombination)`, `open _root_.MvPolynomial hiding X C aeval eval funext comap ext`):
--
--   ```lean
--   lemma nonempty_characterRows [DVR O] [Fintype J] [LinearOrder J] [DecidableEq G] {t : ℕ}
--       {ξ : Fin t → G →* O} [Fintype W] [DecidableEq W] {δ : W → G} {o : W → O[X]}
--       (hξδ : ∀ (v : W) (e : Fin t), ξ e (δ v) = 1)
--       (hδ_poly : ∀ (v : W) (x : Y), aeval (u x (δ v)) (o v * (X - 1)) = 0) {s₀ s : Finset G}
--       {z : G → W ⊕ s₀ ⊕ s → O} (hz : AreCoordinates u (ribetGenerators δ s₀ s) z)
--       {γ a : G} (hξγ : ∀ e : Fin t, ξ e γ = 1) (c₁ : O) (hp : p ≠ 0)
--       (hε : ∀ (e : Fin t) (k : J × Bool), p ∣ (ε k.1).eval (ξ e (φ k)) - 1) {C : O}
--       {q : Fin t → (MvPolynomial J O)[G]}
--       (hq : ∀ e e' : Fin t, polyChar J (ξ e') (q e) = if e' = e then .C C else 0)
--       (ty : J →o Fin t) {b : Fin t → ℕ∞}
--       (h_cost : ∀ (e : Fin t) (Z : Submodule O (G → Unit → QuotSpan p)),
--         (∀ c ∈ Z, IsCharacterCocycle u (ξ e) δ γ a c) →
--         HasTriangleCost Z (fun j : J ↦ τ (j, true)) (fun j : J ↦ τ (j, false))
--           (fun j : J ↦ φ (j, true)) (fun j : J ↦ φ (j, false)) {j : J | ty j = e} C (b e))
--       (h_detect : ∀ (e : Fin t) (Z : Submodule O (G → Unit → QuotSpan p)),
--         (∀ c ∈ Z, IsCharacterCocycle u (ξ e) δ γ a c) → IsDetectedBy Z s) :
--       Nonempty (CharacterRows u ξ δ o s₀ s γ a c₁ C p τ φ ε ty b)
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.QuotSpan` (definitions bundle `GRHReadableT022` of this split); `GRHReadable.New.DVR` (definitions bundle `GRHReadableT023` of this split); `GRHReadable.New.Selmer.AreCoordinates`, `GRHReadable.New.Selmer.HasTriangleCost`, `GRHReadable.New.Selmer.IsCharacterCocycle`, `GRHReadable.New.Selmer.IsDetectedBy`, `GRHReadable.New.Selmer.polyChar` and `GRHReadable.New.Selmer.ribetGenerators` (definitions bundle `GRHReadableT167` of this split); `GRHReadable.New.Selmer.CharacterRows` (definitions bundle `GRHReadableT176` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Selmer.exists_isCommonRibetElement_addVal_le` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_4e.hex_fe.Def_GRHReadableT176

section

attribute [-instance] _root_.GRHReadable.New.Data.instFintypeChosenPlace _root_.GRHReadable.New.Exchange.instDecidableEqLineIndex _root_.GRHReadable.New.Filling.instFintypeResidueGL _root_.GRHReadable.New.Floors.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHReadable.New.Floors.isClosed_skewAdjoint _root_.GRHReadable.New.Space.Splitting.instMulActionMatrixOfForall _root_.GRHReadable.New.ThetaTori.IsHermitianAction.instFintypeMulKernel _root_.GRHReadable.New.ThetaTori.instNeZeroStar_solutions _root_.GRHReadable.New.Variety.PadicTest.algebraGenericRing _root_.GRHReadable.New.Variety.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHReadable.New.Variety.TangentBound.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.TangentBound.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraAinfCarrierOFlat _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instAlgebraThickening _root_.GRHReadable.New.Variety.instFiniteDualNumber_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.Variety.instIsScalarTowerAinfOFlatCarrier _root_.GRHReadable.New.Variety.instNeZeroNatFactorial_solutions _root_.GRHReadable.New.instFiniteSemidirectProduct_solutions _root_.GRHReadable.New.instFintypeSubtypeGeneralLinearGroupMemSubgroupHyperplaneGroupOfFinite _root_.GRHReadable.New.instFintypeTwistGL _root_.GRHReadable.New.instHasLimitDiscreteOverScheme_solutions _root_.GRHReadable.New.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.isProper_pi
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

section RibetFirstOrder

namespace New.Selmer

open _root_.IsDiscreteValuationRing _root_.GRHReadable.Matrix _root_.Matrix _root_.Module _root_.Matrix.Module _root_.Submodule _root_.GRHReadable.Polynomial _root_.Polynomial _root_.MonoidAlgebra _root_.GRHReadable.Finset _root_.Finset _root_.Sum _root_.CompleteLattice

open _root_.Finsupp (linearCombination)

open _root_.MvPolynomial hiding X C aeval eval funext comap ext

attribute [local instance] algebraMvPolynomial

section Steps

variable {O L Y G J σ W : Type} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [DecidableEq σ]
  [Group G] (u : Y → G →* Matrix σ σ O) {S : Subalgebra O (Y → MvPolynomial J L)}
  (𝒥 : Submodule S (Y → MvPolynomial J L))

variable {p : O} {τ φ : J × Bool → G} {ε : J → O[X]}

lemma nonempty_characterRows [DVR O] [Fintype J] [LinearOrder J] [DecidableEq G] {t : ℕ}
    {ξ : Fin t → G →* O} [Fintype W] [DecidableEq W] {δ : W → G} {o : W → O[X]}
    (hξδ : ∀ (v : W) (e : Fin t), ξ e (δ v) = 1)
    (hδ_poly : ∀ (v : W) (x : Y), aeval (u x (δ v)) (o v * (X - 1)) = 0) {s₀ s : Finset G}
    {z : G → W ⊕ s₀ ⊕ s → O} (hz : AreCoordinates u (ribetGenerators δ s₀ s) z)
    {γ a : G} (hξγ : ∀ e : Fin t, ξ e γ = 1) (c₁ : O) (hp : p ≠ 0)
    (hε : ∀ (e : Fin t) (k : J × Bool), p ∣ (ε k.1).eval (ξ e (φ k)) - 1) {C : O}
    {q : Fin t → (MvPolynomial J O)[G]}
    (hq : ∀ e e' : Fin t, polyChar J (ξ e') (q e) = if e' = e then .C C else 0)
    (ty : J →o Fin t) {b : Fin t → ℕ∞}
    (h_cost : ∀ (e : Fin t) (Z : Submodule O (G → Unit → QuotSpan p)),
      (∀ c ∈ Z, IsCharacterCocycle u (ξ e) δ γ a c) →
      HasTriangleCost Z (fun j : J ↦ τ (j, true)) (fun j : J ↦ τ (j, false))
        (fun j : J ↦ φ (j, true)) (fun j : J ↦ φ (j, false)) {j : J | ty j = e} C (b e))
    (h_detect : ∀ (e : Fin t) (Z : Submodule O (G → Unit → QuotSpan p)),
      (∀ c ∈ Z, IsCharacterCocycle u (ξ e) δ γ a c) → IsDetectedBy Z s) :
    Nonempty (CharacterRows u ξ δ o s₀ s γ a c₁ C p τ φ ε ty b) := by
  sorry

end Steps

end New.Selmer

end RibetFirstOrder
end GRHReadable
end
