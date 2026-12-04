-- Prove2me | Theorems.hex_ed.hex_33.Thm_GlobalTheory_CompanionTheory_SiegLoc_UnimodSeries_densAt_eq_densAt_one_of_isUnimod
-- name    : GlobalTheory.CompanionTheory.SiegLoc.UnimodSeries.densAt_eq_densAt_one_of_isUnimod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:08:41.748208+00:00
-- url     : https://prove2.me/theorems/ed333e8e-6e9f-5cf4-8891-656ddfbeb86a
-- title:
--   Unimod Series: dens At eq dens At one of is Unimod
-- statement:
--   The Unimod Series construction uses the dens At eq dens At one of is Unimod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedFormulaPolynomialGen.lean#L69-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedFormulaPolynomialGen.lean#L69-L76

import Mathlib
import Definitions.hex_91.hex_52.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhitGenOf
import Definitions.hex_41.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardPreimageHom
import Definitions.hex_a3.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeriesEqDens
import Definitions.hex_d1.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianCharacterOrthogonality
import Definitions.hex_6d.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianRepCountFourierExpansion
import Definitions.hex_06.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedFormulaPolynomialGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory.PfSWUS.Loc GlobalTheory.CompanionTheory.LocalDens Filter Topology Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegLoc GlobalTheory.CompanionTheory.SiegLoc.UnimodSeries
variable {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.SiegLoc.UnimodSeries.densAt_eq_densAt_one_of_isUnimod {σ : R →+* R} {ϖ : R} {q : ℕ} {ε : ℤ} (hU : IsUnrQuad R σ ϖ q ε) {m n : ℕ}
    (S : Matrix (Fin m) (Fin m) R) (T : Matrix (Fin n) (Fin n) R) (hS : IsUnimod σ S) (hT : IsUnimod σ T)
    (k : ℕ) (hk : 1 ≤ k) : densAt σ ϖ S T k = densAt σ ϖ S T 1 := by sorry
