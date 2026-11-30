-- Prove2me | Theorems.hex_ed.hex_97.Thm_Formalism_MainNotions_N_WachTwistedLattices_PowerSeriesTruncation_algHom_eq_subst
-- name    : Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation.algHom_eq_subst
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T17:36:43.676502+00:00
-- url     : https://prove2.me/theorems/ed97dee8-8f9e-42d1-a28d-953b16bff1a3
-- title:
--   Power Series Truncation: alg Hom eq subst
-- statement:
--   The Power Series Truncation construction uses the alg Hom eq subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ConstantCoeffAlgHom.lean#L99-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ConstantCoeffAlgHom.lean#L99-L103

import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.NumberTheory.Padics.MahlerBasis
import Definitions.hex_70.hex_c3.Def_Formalism_SharpRestriction_LevelLetterCocycles_ConstantCoeffAlgHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.WachTwistedLattices Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation
variable {O : Type*} [CommRing O]

theorem Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation.algHom_eq_subst (ψ : PowerSeries O →ₐ[O] PowerSeries O)
    (hψ : constantCoeff (ψ X) = 0) (a : PowerSeries O) : ψ a = a.subst (ψ X) := by sorry
