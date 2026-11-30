-- Prove2me | Theorems.hex_fd.hex_b0.Thm_Formalism_L2_G_Model_prod_emb_Pol
-- name    : Formalism.L2.G.Model.prod_emb_Pol
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:50:36.284221+00:00
-- url     : https://prove2.me/theorems/fdb0371e-1c49-44d6-9e4c-f086408e06de
-- title:
--   Model: prod emb Pol
-- statement:
--   The Model construction uses the prod emb Pol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/PolynomialThetaProduct.lean#L217-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/PolynomialThetaProduct.lean#L217-L221

import Definitions.hex_95.hex_e4.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LetterB
import Definitions.hex_5b.hex_c5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_PolynomialThetaProduct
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
variable {S : Type} [Fintype S] [DecidableEq S]

theorem Formalism.L2.G.Model.prod_emb_Pol {R : Type} [CommRing R] {k : ℕ} (d : S → ℕ) (P : S → MvPolynomial (Fin k) R)
    (hP : ∀ s, P s ∈ Hd R k (d s)) : ∏ s, embS R s (P s) ∈ Pol R k d := by sorry
