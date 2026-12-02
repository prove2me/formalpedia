-- Prove2me | Theorems.hex_ed.hex_34.Thm_P2M_LateralTheory_E_TruncationInclusionIso__T_f_fc86e828ee33
-- name    : P2M_LateralTheory_E_TruncationInclusionIso__T_f_fc86e828ee33
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T16:04:06.71917+00:00
-- url     : https://prove2.me/theorems/ed341068-7c5a-5338-8235-ba387c239347
-- title:
--   P2 M Lateral Theory E Truncation Inclusion Iso  T f fc86e828ee33: P2 M Lateral Theory E Truncation Inclusion Iso  T f fc86e828ee33
-- statement:
--   The P2 M Lateral Theory E Truncation Inclusion Iso  T f fc86e828ee33 construction uses the P2 M Lateral Theory E Truncation Inclusion Iso  T f fc86e828ee33 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/Truncation.lean#L51-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/Truncation.lean#L51-L55

import Definitions.hex_b8.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_TruncPf
import Definitions.hex_fc.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_Truncation
import Theorems.hex_26.hex_33.Thm_LateralTheory_E_t_E3Cut_RE_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.TruncationPieces LateralTheory.E.FiltPf LateralTheory.E.TruncPf
open CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.TruncationInclusionIso
variable {C : Type*} [Category C] [HasZeroMorphisms C] [HasZeroObject C]
local notation "eG" => ComplexShape.embeddingUpIntGE

theorem P2M_LateralTheory_E_TruncationInclusionIso__T_f_fc86e828ee33 (K : CochainComplex C ℤ) (a : ℤ) {k : ℕ} {i : ℤ} (hk : (eG a).f k = i) :
    (ιT K a).f i = comp K a hk := by sorry

alias «LateralTheory».«E».«TruncationInclusionIso».«ιT_f» := P2M_LateralTheory_E_TruncationInclusionIso__T_f_fc86e828ee33
