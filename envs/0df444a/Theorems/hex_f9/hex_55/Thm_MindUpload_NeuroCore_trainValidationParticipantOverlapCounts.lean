-- Prove2me | Theorems.hex_f9.hex_55.Thm_MindUpload_NeuroCore_trainValidationParticipantOverlapCounts
-- name    : MindUpload.NeuroCore.trainValidationParticipantOverlapCounts
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-04T20:55:50.579128+00:00
-- url     : https://prove2.me/theorems/f955ee5c-5c04-5156-8682-8289fcd9b78f
-- title:
--   How many random EEG window splits leave a test participant genuinely unseen?
-- statement:
--   A participant-level evaluation distinguishes test windows whose participants occur in the training set, occur only in the validation set, or occur in neither. Fix one test window, and let $S$ be a finite set of the other eligible windows. Let $P\subseteq S$ be the set of all other eligible windows belonging to that same participant, with $N=|S|$ and $m=|P|$. Count ordered choices of disjoint subsets $A,B\subseteq S$ with $|A|=t$ and $|B|=v$, for training and validation respectively. All other windows are unused or in the test set.
--
--   Prove that the numbers of choices in the three categories (training overlap; validation overlap without training overlap; neither) are respectively
--   $$
--   \begin{aligned}
--   C_{\mathrm{train}} & = \left[\binom Nt-\binom{N-m}t\right]\binom{N-t}v,\\
--   C_{\mathrm{validation\ only}} & = \binom{N-m}t\binom{N-t}v-\binom{N-m}t\binom{N-m-t}v,\\
--   C_{\mathrm{unseen}} & = \binom{N-m}t\binom{N-m-t}v .
--   \end{aligned}
--   $$
--   Binomial coefficients with a lower argument exceeding the upper argument are zero; natural subtraction in the formalization is truncated at zero. Conditioned on the fixed test window and a uniform split of the remaining eligible windows, dividing by the total number of splits gives the category probabilities whenever that total is positive.
--
--   The result quantifies the distinction between avoiding training overlap and achieving genuinely unseen-participant evaluation under a window-level split. It counts assignments under the specified sampling model, not performance, leakage from temporal correlation, or the effect of grouping participants in an actual dataset.
-- source:
--   https://mind-upload.com/projects/neurocore/

import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open scoped BigOperators
namespace MindUpload.NeuroCore

theorem trainValidationParticipantOverlapCounts
    {W : Type*} [DecidableEq W] (S P : Finset W) (hP : P ⊆ S) (t v : ℕ) :
    let splits := (S.powersetCard t).sigma (fun A => (S \ A).powersetCard v)
    let noTrain := splits.filter (fun z => Disjoint z.1 P)
    let unseen := noTrain.filter (fun z => Disjoint z.2 P)
    (splits \ noTrain).card =
      (S.card.choose t - (S.card - P.card).choose t) * (S.card - t).choose v ∧
    (noTrain \ unseen).card =
      (S.card - P.card).choose t * (S.card - t).choose v -
      (S.card - P.card).choose t * (S.card - P.card - t).choose v ∧
    unseen.card = (S.card - P.card).choose t * (S.card - P.card - t).choose v := by sorry
end MindUpload.NeuroCore
