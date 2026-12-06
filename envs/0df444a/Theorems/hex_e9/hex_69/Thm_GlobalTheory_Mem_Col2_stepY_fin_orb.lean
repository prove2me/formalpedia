-- Prove2me | Theorems.hex_e9.hex_69.Thm_GlobalTheory_Mem_Col2_stepY_fin_orb
-- name    : GlobalTheory.Mem.Col2.stepY_fin_orb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:09:21.082495+00:00
-- url     : https://prove2.me/theorems/e969af62-5c5a-50a4-bbfb-9ac1b2e848d2
-- title:
--   Col2: step Y fin orb
-- statement:
--   The Col2 construction uses the step Y fin orb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtUHInjective.lean#L64-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtUHInjective.lean#L64-L113

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Matrix
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
  (y : Ys X n) (β : Type) [Fintype β] [DecidableEq β] (Λ : β → LevFam X.E X.K n SG) (Θ : β → LevQFam X.E X.K n Q)
  (pref : DecoF X.E n ST SG Q → Prop)

theorem GlobalTheory.Mem.Col2.stepY_fin_orb (hX : X.Ok) (hI : ∀ b P, (Θ b P).H.FiniteIndex)
    (hy : ∀ N, Submodule.IsLattice X.E N → (y.ys N).Finite) (b : β) :
    Finite (MulAction.orbitRel.Quotient ((stepY ST y β Λ Θ pref).G b) ((stepY ST y β Λ Θ pref).D b)) := by sorry
