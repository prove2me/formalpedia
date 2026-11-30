-- Prove2me | Theorems.hex_de.hex_dc.Thm_Formalism_MainNotions_UnusedSlot80_UGen_value0
-- name    : Formalism.MainNotions.UnusedSlot80.UGen.value0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:45:01.431389+00:00
-- url     : https://prove2.me/theorems/dedc5d10-3eb2-57b6-b04c-aaf6ad184083
-- title:
--   UGen: value0
-- statement:
--   The UGen construction uses the value0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/InId0OfMem.lean#L56-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/InId0OfMem.lean#L56-L91

import Definitions.hex_af.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvLevAtOf
import Definitions.hex_9d.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevLetEMul
import Definitions.hex_bb.hex_9a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrtFamDet
import Definitions.hex_84.hex_7c.Def_Formalism_SharpRestriction_LevelLetterCocycles_InId0OfMem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UGen
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
variable [IsDomain O]

theorem Formalism.MainNotions.UnusedSlot80.UGen.value0 (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) (a : ZMod n) (z : LetA O n) (hz : z ∈ W.AΔ) :
    ∃ (o : O) (w : LetA O n), w ∈ W.AΔ ∧
      (letE a : LetA O n) * z = letE a * (algebraMap O (LetA O n) o + W.π₀ * w) := by sorry
