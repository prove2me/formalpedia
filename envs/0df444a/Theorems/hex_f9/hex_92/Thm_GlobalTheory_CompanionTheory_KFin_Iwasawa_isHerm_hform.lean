-- Prove2me | Theorems.hex_f9.hex_92.Thm_GlobalTheory_CompanionTheory_KFin_Iwasawa_isHerm_hform
-- name    : GlobalTheory.CompanionTheory.KFin.Iwasawa.isHerm_hform
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:34:08.407988+00:00
-- url     : https://prove2.me/theorems/f992a8ec-4500-58be-bf24-bf58452a9a2d
-- title:
--   Iwasawa: is Herm hform
-- statement:
--   The Iwasawa construction uses the is Herm hform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MaxEvenLatticeFlagTransitiveLocal.lean#L61-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MaxEvenLatticeFlagTransitiveLocal.lean#L61-L73

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_31.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MaxEvenLatticeFlagTransitiveLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.Iwasawa
variable {R : Type} [CommRing R] (c : R →+* R) (𝔬 : Subring R)
variable {n r : ℕ}

theorem GlobalTheory.CompanionTheory.KFin.Iwasawa.isHerm_hform (hc : ∀ a, c (c a) = a) (Jm : Matrix (Fin n) (Fin n) R)
    (hJ : ∀ i j, c (Jm j i) = Jm i j) : IsHerm c (Formalism.UG.hform c Jm) := by sorry
