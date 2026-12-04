-- Prove2me | Theorems.hex_f4.hex_20.Thm_GlobalTheory_Doubling_tendsto_cutIdele
-- name    : GlobalTheory.Doubling.tendsto_cutIdele
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:42:33.4659+00:00
-- url     : https://prove2.me/theorems/f420e57a-107d-5a72-95af-09d9fa6f69e2
-- title:
--   Doubling: tendsto cut Idele
-- statement:
--   The Doubling construction uses the tendsto cut Idele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitFinCutIdeleOfNotMem.lean#L82-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitFinCutIdeleOfNotMem.lean#L82-L90

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_e8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialOfLocal
import Definitions.hex_7d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitFinCutIdeleOfNotMem
import Theorems.hex_cb.hex_63.Thm_GlobalTheory_LocalGlobalChar_ev_ind
import Theorems.hex_e5.hex_9f.Thm_GlobalTheory_LocalGlobalChar_tendsto_eps_tens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU Filter Topology
open GlobalTheory.LocalGlobalChar (eps ev_ind tendsto_eps_tens)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.Doubling.tendsto_cutIdele (x : (AF F ⊗[F] E)ˣ) : Tendsto (fun S => cutIdele S x) atTop (𝓝 x) := by sorry
