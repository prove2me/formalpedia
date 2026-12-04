-- Prove2me | Theorems.hex_fe.hex_14.Thm_GlobalTheory_Mem_Col2_Th_VacIn_eNat_rec
-- name    : GlobalTheory.Mem.Col2.Th.VacIn.eNat_rec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:06:14.17756+00:00
-- url     : https://prove2.me/theorems/fe14f2e9-8cf2-57a6-b053-eb19f5541f18
-- title:
--   Vac In: e Nat rec
-- statement:
--   The Vac In construction uses the e Nat rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsDiscriminantTwelfthRootOfIdealLatticeIffDelta1.lean#L185-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsDiscriminantTwelfthRootOfIdealLatticeIffDelta1.lean#L185-L185

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsDiscriminantTwelfthRootOfIdealLatticeIffDelta1
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.Th
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.L2.Ker
variable {R : Ranks} (H : Host R) {ι : Type} [Fintype ι] (emb : ι → H.E →+* ℂ)
variable (D : D7)
variable {D} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}

theorem GlobalTheory.Mem.Col2.Th.VacIn.eNat_rec (V : VacIn D.host (TaylorLogMetric.embT D) cc δ) (χ : TaylorLogMetric.IdE D → ℂ) : V.eNat χ = V.toRec.eNat χ := by sorry
