-- Prove2me | Theorems.hex_eb.hex_bc.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_Conv_triangular
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.Conv.triangular
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:39:00.52249+00:00
-- url     : https://prove2.me/theorems/ebbc075c-77db-47d5-8280-d2f81a7b484b
-- title:
--   Conv: triangular
-- statement:
--   The Conv construction uses the triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ConvEqSum.lean#L33-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ConvEqSum.lean#L33-L54

import Mathlib
import Definitions.hex_6d.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_ConvEqSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.Conv
variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.Conv.triangular {ι : Type} [Fintype ι] (D : ι → ℤ → M) (m : ℤ) (hD : ∀ a, ∀ k < m, D a k = 0)
    (hind : LinearIndependent L (fun a => D a m)) (g : ι → PowerSeries L) (b : ℕ)
    (hsum : ∀ k < m + b, ∑ a, conv (g a) (D a) k = 0) :
    ∀ a, (PowerSeries.X : PowerSeries L) ^ b ∣ g a := by sorry
