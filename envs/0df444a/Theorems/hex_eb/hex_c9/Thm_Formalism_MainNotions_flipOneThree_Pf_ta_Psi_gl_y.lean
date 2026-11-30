-- Prove2me | Theorems.hex_eb.hex_c9.Thm_Formalism_MainNotions_flipOneThree_Pf_ta_Psi_gl_y
-- name    : Formalism.MainNotions.flipOneThree.Pf.ta_Psi_gl_y
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:03:33.175166+00:00
-- url     : https://prove2.me/theorems/ebc97f27-8537-5e04-920c-327f9b88110f
-- title:
--   Pf: ta Psi gl y
-- statement:
--   The Pf construction uses the ta Psi gl y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/TaIntOfRename.lean#L172-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/TaIntOfRename.lean#L172-L193

import Definitions.hex_47.hex_b6.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ExplicitMapOntoTwoLetterSpace
import Definitions.hex_de.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsIffIntegral
import Definitions.hex_b2.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_QaNuNextAdd
import Definitions.hex_4f.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TaIntOfRename
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.CountingSumsFrames.Har4 Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
variable {K : Type} [Field K] {m : ℕ}

theorem Formalism.MainNotions.flipOneThree.Pf.ta_Psi_gl_y (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (hg : IsUnit g.det) (g' : GL (Fin (m + 1)) K)
    (hg' : (g' : Matrix (Fin (m + 1)) (Fin (m + 1)) K) = g⁻¹) (b : MvPolynomial (Fin (m + 1)) K) :
    PsiXY K m (glAct g' (rename Sum.inr b)) =
      blockEmb K false (aeval (fun i => C g.det * rowAct K g⁻¹ (covY K m i)) b) := by sorry
