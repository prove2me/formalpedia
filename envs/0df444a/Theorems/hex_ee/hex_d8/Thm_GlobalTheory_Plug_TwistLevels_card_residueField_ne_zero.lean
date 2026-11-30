-- Prove2me | Theorems.hex_ee.hex_d8.Thm_GlobalTheory_Plug_TwistLevels_card_residueField_ne_zero
-- name    : GlobalTheory.Plug.TwistLevels.card_residueField_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:25:25.004356+00:00
-- url     : https://prove2.me/theorems/eed85a0b-208f-50e5-a341-f3af742882c9
-- title:
--   Twist Levels: card residue Field ne zero
-- statement:
--   The Twist Levels construction uses the card residue Field ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CardKPNeZero.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CardKPNeZero.lean#L25-L29

import Mathlib
import Definitions.hex_a8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResCharConj
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_eb.hex_af.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CardKPNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Plug GlobalTheory.Plug.TwistLevels
open Formalism.L2.Host

theorem GlobalTheory.Plug.TwistLevels.card_residueField_ne_zero {L : Type} [Field L] [NumberField L] (Q : HeightOneSpectrum (𝓞 L)) : Nat.card (kP Q) ≠ 0 := by sorry
