-- Prove2me | Theorems.hex_fd.hex_99.Thm_Formalism_L2_G_Model_extO_colSpan
-- name    : Formalism.L2.G.Model.extO_colSpan
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:43:01.548176+00:00
-- url     : https://prove2.me/theorems/fd99ce01-21bf-5bf3-9eb7-fa0983f571da
-- title:
--   Model: ext O col Span
-- statement:
--   The Model construction uses the ext O col Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSidePos.lean#L198-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSidePos.lean#L198-L248

import Definitions.hex_bf.hex_c3.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideLat
import Definitions.hex_3a.hex_a1.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSidePos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}

theorem Formalism.L2.G.Model.extO_colSpan (h : HidaSetting p n' W Qq O Kf ι σ j w) {k : ℕ} (g : Matrix (Fin k) (Fin k) Qq) (s : ℕ) :
    extO O ι σ s (colSpan W g) = colSpan O (la_tw ι σ s g) := by sorry
