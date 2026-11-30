-- Prove2me | Theorems.hex_e4.hex_25.Thm_LateralTheory_E_t_D3Cut_slantHom_zero
-- name    : LateralTheory.E.t_D3Cut.slantHom_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:43:23.385131+00:00
-- url     : https://prove2.me/theorems/e425f5ab-9753-59a3-b7dd-9c34add9236a
-- title:
--   t D3 Cut: slant Hom zero
-- statement:
--   The t D3 Cut construction uses the slant Hom zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleGroupHomologySlantOfDeltaCochain.lean#L44-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleGroupHomologySlantOfDeltaCochain.lean#L44-L44

import Definitions.hex_6a.hex_f5.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterDThree
import Definitions.hex_03.hex_f5.Def_Development_EtaleCohomology_EtaleSheaves_EtaleGroupHomologySlantOfDeltaCochain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_D3Cut
variable (R : Type) [CommRing R] {Γ : Type} [Group Γ] (X : Scheme.{0}) {m : ℕ}

theorem LateralTheory.E.t_D3Cut.slantHom_zero : slantHom R X (0 : (Fin m → Γ) →₀ R) = 0 := by sorry
