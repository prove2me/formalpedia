-- Prove2me | Theorems.hex_f6.hex_1a.Thm_GlobalTheory_Mem_Col2_TilX_eq_extM_of_ext
-- name    : GlobalTheory.Mem.Col2.TilX.eq_extM_of_ext
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:04:41.498749+00:00
-- url     : https://prove2.me/theorems/f61a5d35-e94d-5d3a-ac88-2bd1aa1cb1e0
-- title:
--   Til X: eq ext M of ext
-- statement:
--   The Til X construction uses the eq ext M of ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianFormLastCoordinateUniformizerVectorSelf.lean#L953-L999
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianFormLastCoordinateUniformizerVectorSelf.lean#L953-L999

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_cd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoordsStatement
import Definitions.hex_45.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnsPeriodMapDatumOkAndOverLevelPrime
import Definitions.hex_dd.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtMCastSuccLast
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValDetSubOneLt
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_9c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteOrbitsOfFiniteFibres
import Definitions.hex_9f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormLastCoordinateUniformizerVectorSelf
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TilX
variable {E R : Type} [Field E] [CommRing R] {N n : ℕ} (hN : N = n + 1)

theorem GlobalTheory.Mem.Col2.TilX.eq_extM_of_ext (φ : E →+* R) {a : E} (ha : a ≠ 0) {M : Matrix (Fin N) (Fin n) E}
    (hM : ∀ b j, M b j = if b = Br.iC hN j then 1 else 0) {g' : Matrix (Fin n) (Fin n) R} {g : Matrix (Fin N) (Fin N) R}
    (h1 : g * M.map φ = M.map φ * g') (h2 : g *ᵥ (fun b => φ ((Pi.single (Br.iL hN) a : Fin N → E) b)) = fun b => φ ((Pi.single (Br.iL hN) a : Fin N → E) b)) :
    g = extM hN g' := by sorry
