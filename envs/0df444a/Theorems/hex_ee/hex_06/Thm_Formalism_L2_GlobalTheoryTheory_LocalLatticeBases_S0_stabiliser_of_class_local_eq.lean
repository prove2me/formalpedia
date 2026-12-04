-- Prove2me | Theorems.hex_ee.hex_06.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_stabiliser_of_class_local_eq
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.stabiliser_of_class_local_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:33:43.875418+00:00
-- url     : https://prove2.me/theorems/ee0608b5-0927-5cdf-929f-4d339af0e28e
-- title:
--   S0: stabiliser of class local eq
-- statement:
--   The S0 construction uses the stabiliser of class local eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/LocalUnitaryOfMatchingZero.lean#L18-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/LocalUnitaryOfMatchingZero.lean#L18-L30

import Definitions.hex_8b.hex_18.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_StabiliserOfLocalTransport
import Definitions.hex_c7.hex_a8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_LocalUnitaryOfMatchingZero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Ideal IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.L2.Forms Matrix Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
variable {D : D7} {u : D.what₂.Word} {i : ℕ} {hi : i ≤ D.R.m}
set_option synthInstance.maxHeartbeats 400000

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.stabiliser_of_class_local_eq (A : AtTTied u) (K : ClsTied u i hi) (v : (D.mem u).A.vT) (c c2 : (D.mem u).C.cls i)
    (g : GL (Fin (D.R.N i)) D.host.E)
    (hP : Formalism.HermitianLatticesTheory.localization₂ (A.Pv v) (mulLat (g : Matrix _ _ D.host.E) (clsCrd D u i hi c2)) =
      Formalism.HermitianLatticesTheory.localization₂ (A.Pv v) (clsCrd D u i hi c))
    (hQ : Formalism.HermitianLatticesTheory.localization₂ (rlvQ A v) (mulLat (g : Matrix _ _ D.host.E) (clsCrd D u i hi c2)) =
      Formalism.HermitianLatticesTheory.localization₂ (rlvQ A v) (clsCrd D u i hi c)) :
    bc (prV (E := D.host.E) (A.eV v).1) ((K.y c).1⁻¹ *
      bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) g * (K.y c2).1) ∈
      stabGL (latS (F := D.host.F) ((A.eV v).1.adicCompletion D.host.F) (intV D.host.E (A.eV v).1) K.lev.Lb) := by sorry
