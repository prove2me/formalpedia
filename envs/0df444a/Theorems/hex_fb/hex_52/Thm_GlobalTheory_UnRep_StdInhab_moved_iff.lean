-- Prove2me | Theorems.hex_fb.hex_52.Thm_GlobalTheory_UnRep_StdInhab_moved_iff
-- name    : GlobalTheory.UnRep.StdInhab.moved_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:43:50.031078+00:00
-- url     : https://prove2.me/theorems/fb520ace-86b3-5da0-941c-1754e37063da
-- title:
--   Std Inhab: moved iff
-- statement:
--   The Std Inhab construction uses the moved iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/StandardHermitianFormHostFieldInhabitant.lean#L76-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/StandardHermitianFormHostFieldInhabitant.lean#L76-L100

import Mathlib
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermForm
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_25.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StandardHermitianFormHostFieldInhabitant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.UnRep GlobalTheory.UnRep.StdInhab
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.UnRep.StdInhab.moved_iff (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (P : Ideal (𝓞 E)) :
    Moved (IsCMField.complexConj E) P ↔ P.map (H.bar : 𝓞 E →+* 𝓞 E) ≠ P := by sorry
