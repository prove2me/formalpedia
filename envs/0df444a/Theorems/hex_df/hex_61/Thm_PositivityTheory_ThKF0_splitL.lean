-- Prove2me | Theorems.hex_df.hex_61.Thm_PositivityTheory_ThKF0_splitL
-- name    : PositivityTheory.ThKF0.splitL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:25:14.63989+00:00
-- url     : https://prove2.me/theorems/df61f3ab-8bb4-59c0-b08f-eac0a062e544
-- title:
--   Th KF0: split L
-- statement:
--   The Th KF0 construction uses the split L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/EvFrame.lean#L31-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/EvFrame.lean#L31-L38

import Definitions.hex_f4.hex_a8.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvModel
import Definitions.hex_0b.hex_81.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvFrame
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory PositivityTheory.ThKF0
open PositivityTheory.Mix.Adapt
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (c : S →ₐ[R] S) {α β : Type} [Fintype α] [Fintype β]

theorem PositivityTheory.ThKF0.splitL (hc : ∀ z, c (c z) = z) (J : Matrix α α S) {J' : Matrix β β S} (hJ : ∀ i j, c (J' j i) = -1 * J' i j)
    (z z' : Matrix (α ⊕ Fin 2) β S) : hTens c (Matrix.fromBlocks J 0 0 !![0, 1; 1, 0]) J' z z' =
      z (.inr 1) ⬝ᵥ DL c J' z' - c (z' (.inr 1) ⬝ᵥ DL c J' z) + hTens c J J' (z.submatrix .inl id) (z'.submatrix .inl id) := by sorry
