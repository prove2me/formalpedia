-- Prove2me | Theorems.hex_f1.hex_1e.Thm_GlobalTheory_WachRank_rank_eq_of_tie
-- name    : GlobalTheory.WachRank.rank_eq_of_tie
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:45:09.380514+00:00
-- url     : https://prove2.me/theorems/f11e826b-0af9-58f9-8443-117ef5856f03
-- title:
--   Wach Rank: rank eq of tie
-- statement:
--   The Wach Rank construction uses the rank eq of tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankReducedLetterMatrixEqRankModMaximal.lean#L246-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankReducedLetterMatrixEqRankModMaximal.lean#L246-L291

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_4a.hex_9e.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HeckeLFunctionIdealEulerProduct
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_4a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankReducedLetterMatrixEqRankModMaximal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WachRank
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {f : ℕ}
    {W : LocWach PD LL O v f} {RA' RW' : Type} [CommRing RA'] [CommRing RW'] [Algebra O RA'] [Algebra O RW']
    {inclR' : RA' →ₐ[O] RW'} {φR : RW' →ₐ[O] RW'} {gR : G → (RW' →ₐ[O] RW')} {πA : RA'}
    (E : EtTie W RA' RW' inclR' φR gR πA)
include E

theorem GlobalTheory.WachRank.rank_eq_of_tie (l : ℕ) [Fact l.Prime] (hl : l ≠ 2) [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O]
    [NeZero f] (h1 : (1 : RW') ∉ Ideal.map (algebraMap O RW') (maximalIdeal O))
    {T T' : LocLat G Qp LL O} {n n' : ℕ} (b : Module.Basis (Fin n) (LetA O f) ↥(W.N T))
    (b' : Module.Basis (Fin n') (LetA O f) ↥(W.N T')) (g : LatHom T.L T'.L) (A : ZMod f → Mx O⟦X⟧ n' n)
    (e : Module.Basis (Fin n) O ↥T.L.T) (e' : Module.Basis (Fin n') O ↥T'.L.T) (a : Mx O n' n)
    (hT : IsCrys PD T.ρ) (hT' : IsCrys PD T'.ρ)
    (hmap : ∀ k, W.map g (b k : W.DD T) = ∑ m, (fun i => inc l O (A i m k) : LetA O f) • (b' m : W.DD T'))
    (ha : ∀ k, g.f (e k : T.V) = ∑ m, algebraMap O LL (a m k) • (e' m : T'.V)) (i : ZMod f) :
    lrank ((A i).map (PowerSeries.map (residue O))) = (a.map (residue O)).rank := by sorry
