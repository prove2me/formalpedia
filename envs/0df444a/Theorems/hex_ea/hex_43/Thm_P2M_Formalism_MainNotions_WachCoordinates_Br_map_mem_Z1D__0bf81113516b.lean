-- Prove2me | Theorems.hex_ea.hex_43.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_map_mem_Z1D__0bf81113516b
-- name    : P2M_Formalism_MainNotions_WachCoordinates_Br_map_mem_Z1D__0bf81113516b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:34:29.235734+00:00
-- url     : https://prove2.me/theorems/ea43b4ae-c018-4873-bb8d-ddf10c86b0b2
-- title:
--   P2 M Formalism Main Notions Wach Coordinates Br map mem Z1 D  0bf81113516b: P2 M Formalism Main Notions Wach Coordinates Br map mem Z1 D  0bf81113516b
-- statement:
--   The P2 M Formalism Main Notions Wach Coordinates Br map mem Z1 D  0bf81113516b construction uses the P2 M Formalism Main Notions Wach Coordinates Br map mem Z1 D  0bf81113516b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LiftFOf.lean#L25-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LiftFOf.lean#L25-L38

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_c4.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftFOf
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

theorem P2M_Formalism_MainNotions_WachCoordinates_Br_map_mem_Z1D__0bf81113516b (F : LatHom T₁.L T₂.L) (w : ↥(W.wachCocyclesDelta T₁)) :
    (W.map F (w : W.DD T₁ × W.DD T₁).1, W.map F (w : W.DD T₁ × W.DD T₁).2) ∈ W.wachCocyclesDelta T₂ := by sorry

alias «Formalism».«MainNotions».«WachCoordinates».«Br».«map_mem_Z1DΔ» := P2M_Formalism_MainNotions_WachCoordinates_Br_map_mem_Z1D__0bf81113516b
