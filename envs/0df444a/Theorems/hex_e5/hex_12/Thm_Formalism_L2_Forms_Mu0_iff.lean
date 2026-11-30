-- Prove2me | Theorems.hex_e5.hex_12.Thm_Formalism_L2_Forms_Mu0_iff
-- name    : Formalism.L2.Forms.Mu0_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:06:50.98506+00:00
-- url     : https://prove2.me/theorems/e5124f71-1ed2-5333-bbe5-5850005f6f6b
-- title:
--   Forms: Mu0 iff
-- statement:
--   The Forms construction uses the Mu0 iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/FormsTied.lean#L128-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/FormsTied.lean#L128-L132

import Definitions.hex_d1.hex_30.Def_Formalism_LocalToGlobal_HermitianForms_LastCoordinateUniformizerVectorSpansOrthogonalLi
import Definitions.hex_f3.hex_ee.Def_Formalism_LocalToGlobal_HermitianForms_TransportT
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7}

theorem Formalism.L2.Forms.Mu0_iff {u : D.what₂.Word} {eV : (D.mem u).A.vT ≃ PlT D u} {K : ClsTied u 0 (Nat.zero_le _)}
    (W : ValTied u eV 0 (Nat.zero_le _) K) (φ : (D.mem u).C.cls 0 → (D.mem u).C.Y 0 → ℂ) :
    φ ∈ (D.mem u).A.Mu0 ↔
      (fun c z => φ c (W.eY.symm z)) ∈ FiC K.lev (embT D) ((D.fm u).lam 0) K.y := by sorry
