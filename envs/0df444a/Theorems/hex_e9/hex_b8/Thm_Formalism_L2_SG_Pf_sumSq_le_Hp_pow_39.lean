-- Prove2me | Theorems.hex_e9.hex_b8.Thm_Formalism_L2_SG_Pf_sumSq_le_Hp_pow_39
-- name    : Formalism.L2.SG.Pf.sumSq_le_Hp_pow_39
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:38:08.976132+00:00
-- url     : https://prove2.me/theorems/e9b858c1-dc34-5ae6-8185-c6c59ede6e4f
-- title:
--   Pf: sum Sq le Hp pow 39
-- statement:
--   The Pf construction uses the sum Sq le Hp pow 39 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NGDictPf.lean#L860-L916
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NGDictPf.lean#L860-L916

import Mathlib
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
import Definitions.hex_64.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGDictPf
import Theorems.hex_15.hex_42.Thm_Formalism_REAL_sumSq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.MainNotions.BridgeLemma Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.NGDict
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} {P : FPair H r}

theorem Formalism.L2.SG.Pf.sumSq_le_Hp_pow_39 (hOK : M.OK) {k : ℕ} (hk : 4 * r + 7 ≤ k) (hG : P.Gv ≠ 0)
    (hex : ∃ (d : Datum P) (t : Term V M r), IsTermOver P d t)
    (hHp : StepHp P) {R : Reps P} {d0 : Datum P} (hS : Steps k R d0) (S : Term V M r → Prop) :
    sumSq R d0 S ≤ ENNReal.ofReal (P.Hp ^ ((39 : ℝ) * ((r : ℝ) + 1) ^ 2)) * nn R d0 := by sorry
