-- Prove2me | Theorems.hex_ef.hex_50.Thm_OAI_GAD_exists_le_weighted_average
-- name    : OAI.GAD.exists_le_weighted_average
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T22:57:52.420809+00:00
-- url     : https://prove2.me/theorems/ef5017c9-26c4-44ed-81a7-60c61537bb11
-- title:
--   Some value of a function is at most its weighted average
-- statement:
--   Let $\alpha$ be a finite set, let $q:\alpha\to\mathbb{R}$ be a probability vector, i.e. $q(a)\ge0$ for all $a\in\alpha$ and $\sum_{a\in\alpha}q(a)=1$, and let $f:\alpha\to\mathbb{R}$ be an arbitrary function.
--
--   **Theorem.** There exists $a\in\alpha$ such that
--
--   $$
--   f(a)\le\sum_{b\in\alpha}q(b)\,f(b).
--   $$
--
--   In probabilistic language: some outcome of a random variable on a finite probability space is at most its expectation. This is the probabilistic-method step of random coding: if a codebook drawn at random has small expected cost, then some fixed codebook has cost at most this expectation.
--
--   **Formalization Note** The set $\alpha$ is a `Fintype`; it is automatically nonempty because the weights sum to $1$. No sign condition on $f$ is needed.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/InformationTheory/AmplitudeDamping/FinitePacking.lean#L53-L67

import Mathlib
import Definitions.hex_7d.hex_9d.Def_AmplitudeDamping
import Definitions.hex_fe.hex_47.Def_OAI_InformationTheory_AmplitudeDamping_Channel
import Definitions.hex_44.hex_ac.Def_OAI_InformationTheory_AmplitudeDamping_MatrixDifferentiation
import Definitions.hex_79.hex_e5.Def_OAI_InformationTheory_AmplitudeDamping_LogDetConvexity
import Definitions.hex_b1.hex_e6.Def_OAI_InformationTheory_AmplitudeDamping_LogDetEntropy
import Definitions.hex_f4.hex_30.Def_OAI_InformationTheory_AmplitudeDamping_Pinching
import Definitions.hex_93.hex_23.Def_OAI_InformationTheory_AmplitudeDamping_GramMatrices
import Definitions.hex_11.hex_29.Def_OAI_InformationTheory_AmplitudeDamping_ScalarDeficit
import Definitions.hex_aa.hex_e3.Def_OAI_InformationTheory_AmplitudeDamping_ThermalEntropy
import Definitions.hex_a3.hex_f3.Def_OAI_InformationTheory_AmplitudeDamping_OutputConvexity
import Definitions.hex_20.hex_74.Def_OAI_InformationTheory_AmplitudeDamping_TensorEntropy
import Definitions.hex_17.hex_cb.Def_OAI_InformationTheory_AmplitudeDamping_PureRecursion
import Definitions.hex_42.hex_17.Def_OAI_InformationTheory_AmplitudeDamping_StateEntropy
import Definitions.hex_0b.hex_ca.Def_OAI_InformationTheory_AmplitudeDamping_EntropyContinuity
import Definitions.hex_ec.hex_61.Def_OAI_InformationTheory_AmplitudeDamping_BlockFactors
import Definitions.hex_45.hex_7e.Def_OAI_InformationTheory_AmplitudeDamping_Naimark
import Definitions.hex_89.hex_c4.Def_OAI_InformationTheory_AmplitudeDamping_HolevoInformation
import Definitions.hex_28.hex_41.Def_OAI_InformationTheory_AmplitudeDamping_OutputEntropy
import Definitions.hex_fe.hex_30.Def_OAI_InformationTheory_AmplitudeDamping_EnsembleBounds
import Definitions.hex_08.hex_7d.Def_OAI_InformationTheory_AmplitudeDamping_PhaseStates
import Definitions.hex_2b.hex_53.Def_OAI_InformationTheory_AmplitudeDamping_PhaseProducts
import Definitions.hex_9b.hex_19.Def_OAI_InformationTheory_AmplitudeDamping_CapacityConverse
import Definitions.hex_41.hex_4b.Def_OAI_InformationTheory_AmplitudeDamping_SequentialMatrices
import Definitions.hex_6d.hex_53.Def_OAI_InformationTheory_AmplitudeDamping_TypicalSets
import Definitions.hex_81.hex_81.Def_OAI_InformationTheory_AmplitudeDamping_TypicalProjectors
import Definitions.hex_72.hex_e6.Def_OAI_InformationTheory_AmplitudeDamping_SequentialDecoder

open OAI OAI.GAD
universe u_1 u_2 u_3
open scoped BigOperators
variable {α : Type u_1} [Fintype α]

theorem OAI.GAD.exists_le_weighted_average (q : α → ℝ) (hq : ∀ a, 0 ≤ q a)
    (hs : ∑ a, q a=1) (f : α → ℝ) : ∃ a, f a ≤ ∑ b, q b*f b := by sorry
