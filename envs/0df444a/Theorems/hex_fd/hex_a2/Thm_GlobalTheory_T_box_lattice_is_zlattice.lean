-- Prove2me | Theorems.hex_fd.hex_a2.Thm_GlobalTheory_T_box_lattice_is_zlattice
-- name    : GlobalTheory.T.box_lattice_is_zlattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:08:26.172572+00:00
-- url     : https://prove2.me/theorems/fda2a9de-863f-5b40-9078-981d4874320e
-- title:
--   T: box lattice is zlattice
-- statement:
--   The T construction uses the box lattice is zlattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoxLatticeIsZlatticeStatement.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoxLatticeIsZlatticeStatement.lean#L19-L21

import Mathlib
import Definitions.hex_18.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxLatticeIsZlattice
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenScaledInt
import Definitions.hex_66.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTracePairingBilinearNondegenerate
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_01.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiFinRat
import Definitions.hex_f8.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxLatticeIsZlatticeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
open GlobalTheory.BoxLattice GlobalTheory.EvAdm
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.box_lattice_is_zlattice : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (a : F), a ≠ 0 →
    ∀ [DiscreteTopology (boxLat F κ a)], IsZLattice ℝ (boxLat F κ a) := by sorry
