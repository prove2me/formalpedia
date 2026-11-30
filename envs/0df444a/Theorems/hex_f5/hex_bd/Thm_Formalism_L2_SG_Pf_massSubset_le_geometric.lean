-- Prove2me | Theorems.hex_f5.hex_bd.Thm_Formalism_L2_SG_Pf_massSubset_le_geometric
-- name    : Formalism.L2.SG.Pf.massSubset_le_geometric
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:37:35.931411+00:00
-- url     : https://prove2.me/theorems/f5bd0dfe-e9e1-5dca-8c4f-a71354f61096
-- title:
--   Pf: mass Subset le geometric
-- statement:
--   The Pf construction uses the mass Subset le geometric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NGDictPf.lean#L205-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NGDictPf.lean#L205-L230

import Mathlib
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
import Definitions.hex_64.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGDictPf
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

theorem Formalism.L2.SG.Pf.massSubset_le_geometric (hOK : M.OK) {k : ℕ} (hk : 2 ≤ k) {R : Reps P} (hBB : StepBB P) (hC2 : MassBoundIndexSets k R)
    (hH : 1 ≤ P.Hp) (d : Datum P) (hs : Summable (fun t : R.RT d => mu P t.1)) (S : Term V M r → Prop) (N : ℕ)
    (h : ∀ t ∈ R.RT d, S t → Icard H t ≤ qF F ^ N) :
    massS R d S ≤ 2 * A0 P * ((qF F : ℝ) ^ N) ^ (k - 1) := by sorry
