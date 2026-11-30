-- Prove2me | Theorems.hex_f3.hex_d1.Thm_Formalism_MainNotions_UnusedSlot80_Split2_pp_pull
-- name    : Formalism.MainNotions.UnusedSlot80.Split2.pp_pull
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:22:48.018135+00:00
-- url     : https://prove2.me/theorems/f3d16379-4a18-506d-bd36-ac08dd051b4a
-- title:
--   Split2: pp pull
-- statement:
--   The Split2 construction uses the pp pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CancelUnitMulUniformizerPow.lean#L367-L431
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CancelUnitMulUniformizerPow.lean#L367-L431

import Definitions.hex_d5.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplittingOfExactnessAndData
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_0d.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_CancelUnitMulUniformizerPow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_dc.hex_81.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.Split2
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem Formalism.MainNotions.UnusedSlot80.Split2.pp_pull [NeZero n] [IsDomain O] (hinj : Function.Injective (algebraMap O LL))
    (hone : IsCrys PD W.one.ρ) {T₂ Y : LocLat G Qp LL O} {ι : LatHom T₂.L Y.L}
    {π : LatHom Y.L W.one.L} (hYc : IsCrys PD Y.ρ) (hmid : ∀ u, W.map π u = 0 → ∃ x, W.map ι x = u)
    (hinjι : ∀ x, W.map ι x = 0 → x = 0) (hπι : ∀ x, W.map π (W.map ι x) = 0)
    (h6d : ∀ x : W.DD T₂, W.map ι x ∈ W.N Y → x ∈ W.N T₂) {e : W.DD W.one}
    (heSpan : W.N W.one = Submodule.span (LetA O n) {e}) (heφ : W.φD W.one e = e)
    (heγ : ∀ g, W.γD W.one g e = e) (c : ZMod n) {g : LetA O n} (hg : g ∈ W.AΔ) {y : W.DD Y}
    (hy : Formalism.MainNotions.LiftingTheory.InNΔi W Y c y) (hyπ : W.map π y = g • ((letE c : LetA O n) • e)) (e' : ℕ)
    (x : W.DD T₂) (hx : W.map ι x ∈ Pp W Y c e') : (W.φA ^ e') g • x ∈ Pp W T₂ c e' := by sorry
