-- Prove2me | Theorems.hex_dc.hex_bc.Thm_GlobalTheory_ChainOnto_HSplitChart_opOf_dualC_splitC
-- name    : GlobalTheory.ChainOnto.HSplitChart.opOf_dualC_splitC
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:46:27.550693+00:00
-- url     : https://prove2.me/theorems/dcbc0c20-5f7f-597b-9f37-e7791c84b65b
-- title:
--   HSplit Chart: op Of dual C split C
-- statement:
--   The HSplit Chart construction uses the op Of dual C split C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LatticeVacuumHeckeIdentitySplitPlaceCharts.lean#L20-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LatticeVacuumHeckeIdentitySplitPlaceCharts.lean#L20-L31

import Mathlib
import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TransferOn
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d6.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuumHeckeIdentitySplitPlace
import Definitions.hex_df.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceIdempotentVacuumHyperspecialDictionaryStatement
import Definitions.hex_db.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPrimeLabelOperatorsEqChartHeckeOperatorsStatement
import Definitions.hex_98.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeVacuumHeckeIdentitySplitPlaceCharts
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep
open GlobalTheory.FinZeta (Gv embV Kv VacFin IsLocKer KerU)
open GlobalTheory.SphTheta (IsStd CayleyRule intMat liftPar)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke IsCommensurated Tj SatU ordL Ov)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChainOnto GlobalTheory.ChainOnto.HSplitChart

theorem GlobalTheory.ChainOnto.HSplitChart.opOf_dualC_splitC {D : D7} {V : HSp D} {M : Type} [AddCommGroup M] [Module ℂ M]
    (π : GA D V →* Module.End ℂ M) (P : Formalism.L2.DIV.Pl D.host.E) (n : ℕ) (z : ℕ → ℂ) :
    GlobalTheory.Hk3.opOf π P (GlobalTheory.Hk3.dualC (GlobalTheory.Hk3.splitC n z)) =
      ∑ j ∈ Finset.range (n + 1), z j • GlobalTheory.Hk3.opOf π P (Finsupp.single (dualLab (splitLab n j)) 1) := by sorry
