-- Prove2me | Theorems.hex_f7.hex_2b.Thm_Formalism_L2_Col_vn_pairAt_re
-- name    : Formalism.L2.Col.vn_pairAt_re
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T05:44:27.993519+00:00
-- url     : https://prove2.me/theorems/f72b3a8c-24d2-5b88-8c30-cc21232afba3
-- title:
--   Col: vn pair At re
-- statement:
--   The Col construction uses the vn pair At re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValNorm.lean#L68-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValNorm.lean#L68-L84

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_fa.hex_84.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkMapInitMinor
import Definitions.hex_97.hex_c1.Def_Formalism_LocalToGlobal_Columns_TiedValNorm
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (lam : X.Tau → DomWeight n) (L : DecoSet X.E n ST SG → Submodule (𝓞 X.E) (Sp X.E n)) (Λ : LevFam X.E X.K n SG)

theorem Formalism.L2.Col.vn_pairAt_re (s : X.K →+* ℂ) (o : Frames (gramC (1 : Matrix (Fin n) (Fin n) X.E) (embAt s X.emb)))
    (ho : ∀ τ, (o.1 τ)ᴴ * gramC (1 : Matrix (Fin n) (Fin n) X.E) (embAt s X.emb) τ * o.1 τ = 1) (F : VV X.K lam) :
    ((formGSD (roundPk X lam L) Λ).pairAt (InfinitePlace.mk s) F F).re =
      (∏ τ, ‖(o.1 τ).det‖ ^ (2 * shiftOf lam τ)) *
        (nfAll lam (Formalism.GradedWeylDivisibility.blockAct ℂ o.1 (MvPolynomial.map s F.1)) (Formalism.GradedWeylDivisibility.blockAct ℂ o.1 (MvPolynomial.map s F.1))).re := by sorry
