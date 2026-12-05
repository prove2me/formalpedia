-- Prove2me | Theorems.hex_f3.hex_f9.Thm_P2M_CrystallineSemistableComparison_GlueL__ch_f29c8bfbc51b
-- name    : P2M_CrystallineSemistableComparison_GlueL__ch_f29c8bfbc51b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:43:00.847+00:00
-- url     : https://prove2.me/theorems/f3f97f8e-f4da-5541-836f-511f9656b4ac
-- title:
--   P2 M Crystalline Semistable Comparison Glue L  ch f29c8bfbc51b: P2 M Crystalline Semistable Comparison Glue L  ch f29c8bfbc51b
-- statement:
--   The P2 M Crystalline Semistable Comparison Glue L  ch f29c8bfbc51b construction uses the P2 M Crystalline Semistable Comparison Glue L  ch f29c8bfbc51b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/FirstChernClassUnique.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AtlasGroupActions/FirstChernClassUnique.lean#L19-L20

import Mathlib
import Definitions.hex_5b.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinBaseChangeP
import Definitions.hex_bd.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_ActSmul
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ec.hex_c1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_FirstChernClassUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open GroundTheory.PAdicHodge
open CrystallineSemistableComparison
open CrystallineSemistableComparison.GlueL'
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (Amp : ∀ M : Model l K, E.LineData M.X → Prop)

theorem P2M_CrystallineSemistableComparison_GlueL__ch_f29c8bfbc51b (hS : ∀ M : Model l K, M.Sm → ∃ D, Amp M D) (M : Model l K) (hM : M.Sm) : Nonempty ((dat Amp).Ch M) := by sorry

alias «CrystallineSemistableComparison».«GlueL'».«ch» := P2M_CrystallineSemistableComparison_GlueL__ch_f29c8bfbc51b
