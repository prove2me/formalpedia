-- Prove2me | Theorems.hex_de.hex_f0.Thm_GroundTheory_Global_isUnramifiedEverywhere_hilbertClassField
-- name    : GroundTheory.Global.isUnramifiedEverywhere_hilbertClassField
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:50:26.874638+00:00
-- url     : https://prove2.me/theorems/def0042e-3fce-5d1f-aa82-23989938e974
-- title:
--   Global: is Unramified Everywhere hilbert Class Field
-- statement:
--   The Global construction uses the is Unramified Everywhere hilbert Class Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/HilbertClassField.lean#L31-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/HilbertClassField.lean#L31-L47

import Mathlib
import Definitions.hex_f5.hex_f5.Def_GroundTheory_GlobalFields_ClassFieldConsequences_TrivialModulus
import Definitions.hex_6e.hex_e6.Def_GroundTheory_GlobalFields_ClassFieldConsequences_HilbertClassField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField IdeleGroup SemiLocal
open GroundTheory.LocalField (restrictAb le_maximalAbelianExtension)
open scoped nonZeroDivisors
noncomputable section
universe u
variable (K : Type u) [Field K] [NumberField K] (Ω : Type u) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

theorem GroundTheory.Global.isUnramifiedEverywhere_hilbertClassField :
    IsUnramifiedEverywhere K (hilbertClassField K Ω) := by sorry
