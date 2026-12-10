-- Prove2me | Theorems.hex_fa.hex_4a.Thm_GlobalTheory_SeeSaw_GSuppAsm_gsupp_of_local
-- name    : GlobalTheory.SeeSaw.GSuppAsm.gsupp_of_local
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T17:43:05.732958+00:00
-- url     : https://prove2.me/theorems/fa4a8936-a5ee-52d6-ba94-a06b5c6bcdf8
-- title:
--   GSupp Asm: gsupp of local
-- statement:
--   The GSupp Asm construction uses the gsupp of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawUnfoldedSupportFixedLevelPlaces.lean#L22-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawUnfoldedSupportFixedLevelPlaces.lean#L22-L60

import Mathlib
import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_ef.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawFixedLevelElementEqProdLocalPartsStatement
import Definitions.hex_1e.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OrderedProdLocalPartsSeparatesPlaceStatement
import Definitions.hex_bd.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawFixedLevelCombinationEqSinglePlaceOnVacuumStatement
import Definitions.hex_4a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrivialAtPlaceCommSeeSawCombinationKeepsVacuumStatement
import Definitions.hex_e3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeesawFirstFlatMapSupportAtLevelPlaceStatement
import Definitions.hex_a4.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawFlatMapContractionSupportAtLevelPlaceStatement
import Definitions.hex_5a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawProdLocalCellsDistinctPlacesStatement
import Definitions.hex_c2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawUnfoldedSupportFixedLevelPlaces
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.GSuppAsm

theorem GlobalTheory.SeeSaw.GSuppAsm.gsupp_of_local : ∀ (D : D7) (c : Comm D) (v : VCom c) (n : ℕ) (G : Fin n → GLoc v), c.Is → v.Is → GPin G → GlobalTheory.LocMod.GSupp1 D → GlobalTheory.LocMod.GSupp2 D → FlatLaw D → ∀ t : Tup c, t.Is → (∀ i, (G i).Chars t) → GSupp (t := t) v := by sorry
