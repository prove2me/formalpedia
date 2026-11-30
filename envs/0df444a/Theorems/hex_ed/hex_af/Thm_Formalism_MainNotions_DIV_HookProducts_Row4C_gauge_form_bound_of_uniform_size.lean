-- Prove2me | Theorems.hex_ed.hex_af.Thm_Formalism_MainNotions_DIV_HookProducts_Row4C_gauge_form_bound_of_uniform_size
-- name    : Formalism.MainNotions.DIV.HookProducts.Row4C.gauge_form_bound_of_uniform_size
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:47:08.964061+00:00
-- url     : https://prove2.me/theorems/edafce04-69cd-5b36-92f5-bb1972d25263
-- title:
--   Row4 C: gauge form bound of uniform size
-- statement:
--   The Row4 C construction uses the gauge form bound of uniform size property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/GaugeFormBoundOfUniformSize.lean#L41-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/GaugeFormBoundOfUniformSize.lean#L41-L91

import Definitions.hex_38.hex_bf.Def_Formalism_SharpRestriction_Divisibility_HookProducts_LwPNonneg
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_79.hex_ba.Def_Formalism_SharpRestriction_Divisibility_HookProducts_GaugeFormBoundOfUniformSize
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.Row4C
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Proofs.HHParts
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.DIV.HookProducts.Row4C.gauge_form_bound_of_uniform_size {eps : ℝ} (Fm : FamP eps) (c2 : Formalism.MainNotions.LocalQuadraticParts.ComplementTwoFamily Fm) :
    ∃ x0 : ℝ, ∀ x ≥ x0, Fm.x1 < x → ∀ (i : Fm.Ix x) u,
      (Fm.L x i).Ga + (Fm.L x i).Fo - (Fm.L x i).Ee u ≤ (Fm.L x i).sc.x ^ EcHH Fm.cOut * (Fm.L x i).sc.b := by sorry
