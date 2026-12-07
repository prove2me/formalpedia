-- Prove2me | Theorems.hex_df.hex_3d.Thm_UpperTheory_exists_local_lattice_of_global_lattice
-- name    : UpperTheory.exists_local_lattice_of_global_lattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:13:55.085907+00:00
-- url     : https://prove2.me/theorems/df3d190b-ce7a-554a-aa74-fb6c46fbe333
-- title:
--   Upper Theory: exists local lattice of global lattice
-- statement:
--   The Upper Theory construction uses the exists local lattice of global lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IdeleLatticeFacts/ExistsLocalLatticeOfGlobalLattice.lean#L132-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IdeleLatticeFacts/ExistsLocalLatticeOfGlobalLattice.lean#L132-L206

import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_29.hex_d4.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutEtaB
import Definitions.hex_82.hex_09.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatRepBI
import Definitions.hex_92.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLocalLatticeIndex
import Definitions.hex_1e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryIdeleCharTrivialCongruentOneModulo
import Definitions.hex_7d.hex_cd.Def_Development_AutomorphicArithmetic_IdeleLatticeFacts_ExistsLocalLatticeOfGlobalLattice
import Theorems.hex_da.hex_ce.Thm_Formalism_MainNotions_Lnk_latF
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Topology Kronecker ComplexOrder Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF GlobalTheory.RealWeilF GlobalTheory.WeilPartsF
open PositivityTheory.ThKW PositivityTheory.ThKW.AutEtaA
open UpperTheory.TP.W

theorem UpperTheory.exists_local_lattice_of_global_lattice :
    ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {nS nT : ℕ}
        (P : HeightOneSpectrum (𝓞 E)) (Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E)), GoodLat Λ →
        ∃ L : Submodule (P.adicCompletionIntegers E) (Matrix (Fin nT) (Fin nS) (P.adicCompletion E)),
          L.FG ∧ Submodule.span (P.adicCompletion E) (L : Set (Matrix (Fin nT) (Fin nS) (P.adicCompletion E))) = ⊤ ∧
          ∀ v, v ∈ L ↔ ∃ x ∈ latF F E nS nT Λ, (x : WOF F E nS nT).map (ev F E P) = v := by sorry
