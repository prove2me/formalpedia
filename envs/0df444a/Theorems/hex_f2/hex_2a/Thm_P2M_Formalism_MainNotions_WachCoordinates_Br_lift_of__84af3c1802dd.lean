-- Prove2me | Theorems.hex_f2.hex_2a.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_lift_of__84af3c1802dd
-- name    : P2M_Formalism_MainNotions_WachCoordinates_Br_lift_of__84af3c1802dd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:10:24.643018+00:00
-- url     : https://prove2.me/theorems/f22a4130-c3ee-4c06-9d25-565b23d83f65
-- title:
--   P2 M Formalism Main Notions Wach Coordinates Br lift of  84af3c1802dd: P2 M Formalism Main Notions Wach Coordinates Br lift of  84af3c1802dd
-- statement:
--   The P2 M Formalism Main Notions Wach Coordinates Br lift of  84af3c1802dd construction uses the P2 M Formalism Main Notions Wach Coordinates Br lift of  84af3c1802dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FinrankEqOneOfBijective.lean#L237-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FinrankEqOneOfBijective.lean#L237-L248

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_c4.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftFOf
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_0e.hex_53.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinrankEqOneOfBijective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {I : BaseId W} {T₁ T₂ : LocLat G Qp LL O}

theorem P2M_Formalism_MainNotions_WachCoordinates_Br_lift_of__84af3c1802dd {Cc : ℝ} (hK : Function.Bijective (algebraMap K₀ K)) (hs : W.s = 1)
    (hp : PD.p ≠ 2) (hR : Formalism.MainNotions.LiftingTheory.coreWR W Cc) (hS : Formalism.MainNotions.LiftingTheory.coreWX W)
    (hH : HodgeExact PD LL O) {C₂ : Coord W I T₂} {C₀ : Coord W I W.one}
    (R : RealExt C₂ C₀) (hE : R.Exact) (hΔ : IsUnit ((W.DelF.card : ℕ) : O))
    (hses : IsSESLat (Qp := Qp) R.ι R.π) (hY : CrysLat PD R.Y) (H₁ Mb₂ hb₂ : ZMod n → ℕ)
    (hJ : ∀ i, JumpsAtE PD T₂ W.emb i (Set.Icc (-(Mb₂ i : ℤ)) (hb₂ i))) (e₀ : C₀.V)
    (he : ∀ i, e₀ ∈ (latOf C₀).N i)
    {j : ℕ} {ty : ZMod n → LT} {cuts : Finset (ZMod n)} {arcLen : ZMod n → ℕ}
    (hC : CutsOK n j ty cuts arcLen) :
    ∀ c ∈ (cutsOf hC).cuts, (R.ext hE).Lift e₀ c (rrPar PD.p n H₁ (Mb₂ + hb₂) cuts) := by sorry

alias «Formalism».«MainNotions».«WachCoordinates».«Br».«lift_of'» := P2M_Formalism_MainNotions_WachCoordinates_Br_lift_of__84af3c1802dd
