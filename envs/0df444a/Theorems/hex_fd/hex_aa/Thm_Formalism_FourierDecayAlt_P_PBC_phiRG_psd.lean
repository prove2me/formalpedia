-- Prove2me | Theorems.hex_fd.hex_aa.Thm_Formalism_FourierDecayAlt_P_PBC_phiRG_psd
-- name    : Formalism.FourierDecayAlt.P.PBC.phiRG_psd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:24:39.502139+00:00
-- url     : https://prove2.me/theorems/fdaa34b8-a2c5-53a4-ae3e-d38883fc018b
-- title:
--   PBC: phi RG psd
-- statement:
--   The PBC construction uses the phi RG psd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBCMean.lean#L30-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBCMean.lean#L30-L147

import Definitions.hex_9f.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCGlob
import Definitions.hex_42.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCMean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {H : Type} {f : ℕ}

theorem Formalism.FourierDecayAlt.P.PBC.phiRG_psd (Y : Finset H) (κ : H → H → ℂ) (hκ : TB.PSDOn Y κ) (U P Q : Fin f → H × ℂ → H × ℂ → ℂ)
    (hblk : ∀ v (Xs : Finset ℂ), (∀ x ∈ Xs, x ≠ 0) → KB.BlockPSD (Y ×ˢ Xs) (Y ×ˢ Xs) (U v) (P v) (Q v))
    (T : Finset (crystallineComparison.V f)) : TB.PSDOn T (phiRG Y κ U P Q) := by sorry
