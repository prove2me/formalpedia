-- Prove2me | Theorems.hex_e5.hex_38.Thm_LateralTheory_EtaleTrace_H_sub
-- name    : LateralTheory.EtaleTrace.H_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:27:12.5988+00:00
-- url     : https://prove2.me/theorems/e5385226-6f8b-5ffb-b689-56da6772bedf
-- title:
--   Etale Trace: H sub
-- statement:
--   The Etale Trace construction uses the H sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LCoprodInjPf.lean#L57-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LCoprodInjPf.lean#L57-L65

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_08.hex_4c.Def_Development_EtaleCohomology_EtaleTrace_LCoprodInjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleTrace

theorem LateralTheory.EtaleTrace.H_sub (R : Type) [CommRing R] (E : Scheme.{0}) (hZ : IsZero ((free R).obj (yoneda.obj E))) (F : Shv R) (n : ℤ) :
    Subsingleton (H R (sch.obj E) F n) := by sorry
