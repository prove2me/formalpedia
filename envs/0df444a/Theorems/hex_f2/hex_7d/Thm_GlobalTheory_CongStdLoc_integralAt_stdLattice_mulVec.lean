-- Prove2me | Theorems.hex_f2.hex_7d.Thm_GlobalTheory_CongStdLoc_integralAt_stdLattice_mulVec
-- name    : GlobalTheory.CongStdLoc.integralAt_stdLattice_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:48:56.477406+00:00
-- url     : https://prove2.me/theorems/f27dfbb2-0259-5ec6-8a11-db8d079fc80a
-- title:
--   Cong Std Loc: integral At std Lattice mul Vec
-- statement:
--   The Cong Std Loc construction uses the integral At std Lattice mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalisationEqStdAtOfCongruentOneAtPrime.lean#L116-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalisationEqStdAtOfCongruentOneAtPrime.lean#L116-L122

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_33.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalizedLatticeEqOfAdelicMatricesAgreeAtPlace
import Definitions.hex_11.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceMoveRationalFrame
import Definitions.hex_f0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypePrimeFramesRightTranslateDifferIntegralGL
import Definitions.hex_a5.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeSpec
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Definitions.hex_b2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumJetsTranslate
import Definitions.hex_86.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalisationEqStdAtOfCongruentOneAtPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CongStdLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {N : ℕ}
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
variable {P : HeightOneSpectrum (𝓞 E)} {L : Submodule (𝓞 E) (Fin N → E)}

theorem GlobalTheory.CongStdLoc.integralAt_stdLattice_mulVec (K : Matrix (Fin N) (Fin N) (E ⊗[F] 𝔸)) (hK : ∀ a b, IntAtA (F := F) P (K a b))
    {z : Fin N → E ⊗[F] 𝔸} (hz : HP P (Formalism.L2.Col.stdLat E N) z) : HP P (Formalism.L2.Col.stdLat E N) (K *ᵥ z) := by sorry
