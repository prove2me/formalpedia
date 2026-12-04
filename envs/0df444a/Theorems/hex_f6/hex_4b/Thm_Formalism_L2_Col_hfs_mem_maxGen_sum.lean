-- Prove2me | Theorems.hex_f6.hex_4b.Thm_Formalism_L2_Col_hfs_mem_maxGen_sum
-- name    : Formalism.L2.Col.hfs_mem_maxGen_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:14:58.061889+00:00
-- url     : https://prove2.me/theorems/f64b09fa-48df-5ed3-b7ac-05f192e3272e
-- title:
--   Col: hfs mem max Gen sum
-- statement:
--   The Col construction uses the hfs mem max Gen sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSLin.lean#L109-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSLin.lean#L109-L124

import Mathlib
import Definitions.hex_72.hex_ce.Def_Formalism_LocalToGlobal_Columns_HeckeInert
import Definitions.hex_66.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HfsAevalRestrict
import Definitions.hex_d4.hex_6a.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV
open Polynomial Module.End
variable {L W : Type} [Field L] [AddCommGroup W] [Module L W]

theorem Formalism.L2.Col.hfs_mem_maxGen_sum {ι : Type} (s : Finset ι) (F : ι → Module.End L W) (c χ : ι → L)
    (hc : ∀ i ∈ s, ∀ j ∈ s, Commute (F i) (F j)) {v : W} (hv : ∀ i ∈ s, v ∈ (F i).maxGenEigenspace (χ i)) :
    v ∈ (∑ i ∈ s, c i • F i).maxGenEigenspace (∑ i ∈ s, c i * χ i) := by sorry
