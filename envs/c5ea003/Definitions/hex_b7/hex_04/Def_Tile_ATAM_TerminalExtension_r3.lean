-- Prove2me | Definitions.hex_b7.hex_04.Def_Tile_ATAM_TerminalExtension_r3
-- name    : Tile_ATAM_TerminalExtension_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T17:09:29.976537+00:00
-- url     : https://prove2.me/theorems/b704a358-02a6-4982-a8ba-40107f929b2e
-- title:
--   Tile.ATAM.TerminalExtension
-- statement:
--   Module `Tile.ATAM.TerminalExtension` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/ATAM/TerminalExtension.lean

import Definitions.hex_f4.hex_be.Def_Tile_ATAM_Locality_r3
import Definitions.hex_e4.hex_ed.Def_Tile_ATAM_Replay_r3
import Definitions.hex_31.hex_2f.Def_Tile_ATAM_Terminal_r3
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Card

/-!
# Fair terminal extensions

An arbitrary infinite attachment schedule need not have a terminal limit: it
may starve an attachment forever.  We instead assign every position/inventory
tile candidate an injective natural-number priority and always take the least
currently enabled priority.  Each chosen candidate occupies its cell forever,
so only finitely many priorities can delay any fixed eventually enabled
candidate.
-/

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A possible attachment location paired with an actual inventory tile. -/
abbrev Candidate (S : System d Label) :=
  Geometry.Position d × {tile // tile ∈ S.tileSet}

/-- The candidate passes the local attachment test in this state. -/
def Candidate.Enabled (S : System d Label) (state : S.State)
    (candidate : S.Candidate) : Prop :=
  S.CanAttach state candidate.1 candidate.2.1

/-- There is an enabled inventory candidate exactly when the state is not
terminal. -/
theorem exists_enabledCandidate_iff_not_terminal (S : System d Label)
    (state : S.State) :
    (∃ candidate : S.Candidate, candidate.Enabled S state) ↔
      ¬S.Terminal state := by
  constructor
  · rintro ⟨⟨p, tile, htile⟩, hattach⟩ hterminal
    exact (S.terminal_iff_no_canAttach state).mp hterminal p tile hattach
  · intro hterminal
    by_contra hnone
    apply hterminal
    apply (S.terminal_iff_no_canAttach state).mpr
    intro p tile hattach
    apply hnone
    exact ⟨⟨p, ⟨tile, hattach.1⟩⟩, hattach⟩

/-- A fixed injective priority code for the countable candidate type.  The
choice is proof infrastructure and carries no tile-model semantics. -/
noncomputable def candidateCode (S : System d Label) : S.Candidate → ℕ :=
  (Countable.exists_injective_nat S.Candidate).choose

theorem candidateCode_injective (S : System d Label) :
    Function.Injective S.candidateCode :=
  (Countable.exists_injective_nat S.Candidate).choose_spec

private theorem exists_enabledCode (S : System d Label) (state : S.State)
    (h : ∃ candidate : S.Candidate, candidate.Enabled S state) :
    ∃ priority : ℕ, ∃ candidate : S.Candidate,
      S.candidateCode candidate = priority ∧ candidate.Enabled S state := by
  rcases h with ⟨candidate, henabled⟩
  exact ⟨S.candidateCode candidate, candidate, rfl, henabled⟩

/-- The least natural-number code of an enabled candidate. -/
noncomputable def selectedPriority (S : System d Label) (state : S.State)
    (h : ∃ candidate : S.Candidate, candidate.Enabled S state) : ℕ := by
  classical
  exact Nat.find (exists_enabledCode S state h)

/-- Least-priority enabled candidate. -/
noncomputable def selectedCandidate (S : System d Label) (state : S.State)
    (h : ∃ candidate : S.Candidate, candidate.Enabled S state) : S.Candidate := by
  classical
  exact Classical.choose (Nat.find_spec (exists_enabledCode S state h))

theorem selectedCandidate_code (S : System d Label) (state : S.State)
    (h : ∃ candidate : S.Candidate, candidate.Enabled S state) :
    S.candidateCode (S.selectedCandidate state h) =
      S.selectedPriority state h := by
  classical
  unfold selectedPriority
  exact (Classical.choose_spec
    (Nat.find_spec (exists_enabledCode S state h))).1

theorem selectedCandidate_enabled (S : System d Label) (state : S.State)
    (h : ∃ candidate : S.Candidate, candidate.Enabled S state) :
    (S.selectedCandidate state h).Enabled S state := by
  classical
  exact (Classical.choose_spec
    (Nat.find_spec (exists_enabledCode S state h))).2

/-- The selected priority is no larger than any enabled candidate priority. -/
theorem selectedCandidate_min (S : System d Label) (state : S.State)
    (h : ∃ candidate : S.Candidate, candidate.Enabled S state)
    (candidate : S.Candidate) (henabled : candidate.Enabled S state) :
    S.candidateCode (S.selectedCandidate state h) ≤
      S.candidateCode candidate := by
  classical
  rw [S.selectedCandidate_code state h]
  unfold selectedPriority
  apply Nat.find_min'
  exact ⟨candidate, rfl, henabled⟩

/-- One greedy transition, or a fixed point when the state is terminal. -/
noncomputable def greedyAdvance (S : System d Label) (state : S.State) :
    S.State := by
  classical
  exact if h : ∃ candidate : S.Candidate, candidate.Enabled S state then
    S.attachState state (S.selectedCandidate state h).1
      (S.selectedCandidate state h).2.1
      (S.selectedCandidate_enabled state h)
  else
    state

theorem greedyAdvance_of_enabled (S : System d Label) (state : S.State)
    (h : ∃ candidate : S.Candidate, candidate.Enabled S state) :
    S.greedyAdvance state =
      S.attachState state (S.selectedCandidate state h).1
        (S.selectedCandidate state h).2.1
        (S.selectedCandidate_enabled state h) := by
  simp only [greedyAdvance, dif_pos h]

theorem oneStep_greedyAdvance (S : System d Label) (state : S.State)
    (h : ∃ candidate : S.Candidate, candidate.Enabled S state) :
    S.OneStep state (S.greedyAdvance state) := by
  rw [S.greedyAdvance_of_enabled state h]
  exact S.canAttach_oneStep state _ _ (S.selectedCandidate_enabled state h)

theorem greedyAdvance_of_terminal (S : System d Label) (state : S.State)
    (h : S.Terminal state) : S.greedyAdvance state = state := by
  have hnone : ¬∃ candidate : S.Candidate, candidate.Enabled S state := by
    exact not_congr (S.exists_enabledCandidate_iff_not_terminal state) |>.mpr
      (not_not_intro h)
  simp only [greedyAdvance, dif_neg hnone]

/-- Greedy states from an arbitrary legal starting state. -/
noncomputable def greedyState (S : System d Label) (initial : S.State) :
    ℕ → S.State
  | 0 => initial
  | n + 1 => S.greedyAdvance (S.greedyState initial n)

@[simp]
theorem greedyState_zero (S : System d Label) (initial : S.State) :
    S.greedyState initial 0 = initial := rfl

@[simp]
theorem greedyState_succ (S : System d Label) (initial : S.State) (n : ℕ) :
    S.greedyState initial (n + 1) =
      S.greedyAdvance (S.greedyState initial n) := rfl

/-- Before the first terminal state, every greedy prefix is a genuine finite
assembly production. -/
theorem finiteProduces_greedyState (S : System d Label) (initial : S.State)
    (n : ℕ) (hbefore : ∀ k, k < n → ¬S.Terminal (S.greedyState initial k)) :
    S.FiniteProduces initial (S.greedyState initial n) := by
  change Relation.ReflTransGen S.OneStep initial (S.greedyState initial n)
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
      have hprefix : ∀ k, k < n →
          ¬S.Terminal (S.greedyState initial k) :=
        fun k hk => hbefore k (hk.trans (Nat.lt_succ_self n))
      have hnont : ¬S.Terminal (S.greedyState initial n) :=
        hbefore n (Nat.lt_succ_self n)
      have henabled : ∃ candidate : S.Candidate,
          candidate.Enabled S (S.greedyState initial n) :=
        (S.exists_enabledCandidate_iff_not_terminal _).mpr hnont
      exact (ih hprefix).tail (by
        simpa only [Nat.succ_eq_add_one, greedyState_succ] using
          S.oneStep_greedyAdvance (S.greedyState initial n) henabled)

/-- If a greedy state is terminal, the first such state is reached by a finite
production. -/
theorem finite_terminalExtension_of_exists (S : System d Label)
    (initial : S.State)
    (hexists : ∃ n, S.Terminal (S.greedyState initial n)) :
    ∃ finish : S.State,
      S.FiniteProduces initial finish ∧ S.Terminal finish := by
  classical
  let N := Nat.find hexists
  have hterminal : S.Terminal (S.greedyState initial N) := Nat.find_spec hexists
  have hbefore : ∀ k, k < N →
      ¬S.Terminal (S.greedyState initial k) := by
    intro k hk hterm
    exact Nat.find_min hexists (by simpa [N] using hk) hterm
  exact ⟨S.greedyState initial N,
    S.finiteProduces_greedyState initial N hbefore, hterminal⟩

/-- Every stage has an enabled candidate when the greedy construction never
reaches a terminal state. -/
theorem enabledCandidate_greedyState_of_never_terminal
    (S : System d Label) (initial : S.State)
    (hnever : ∀ n, ¬S.Terminal (S.greedyState initial n)) (n : ℕ) :
    ∃ candidate : S.Candidate,
      candidate.Enabled S (S.greedyState initial n) :=
  (S.exists_enabledCandidate_iff_not_terminal _).mpr (hnever n)

/-- The nonterminating greedy construction is a genuine omega assembly
sequence. -/
noncomputable def greedyOmega (S : System d Label) (initial : S.State)
    (hnever : ∀ n, ¬S.Terminal (S.greedyState initial n)) :
    S.OmegaSequence initial where
  state := S.greedyState initial
  start := rfl
  step n := by
    have henabled :=
      S.enabledCandidate_greedyState_of_never_terminal initial hnever n
    change S.OneStep (S.greedyState initial n)
      (S.greedyState initial (n + 1))
    rw [S.greedyState_succ]
    exact S.oneStep_greedyAdvance (S.greedyState initial n) henabled

/-- Candidate chosen at stage `n` of a nonterminating greedy construction. -/
noncomputable def greedyChoice (S : System d Label) (initial : S.State)
    (hnever : ∀ n, ¬S.Terminal (S.greedyState initial n)) (n : ℕ) :
    S.Candidate :=
  S.selectedCandidate (S.greedyState initial n)
    (S.enabledCandidate_greedyState_of_never_terminal initial hnever n)

theorem greedyChoice_enabled (S : System d Label) (initial : S.State)
    (hnever : ∀ n, ¬S.Terminal (S.greedyState initial n)) (n : ℕ) :
    (S.greedyChoice initial hnever n).Enabled S
      (S.greedyState initial n) := by
  unfold greedyChoice
  exact S.selectedCandidate_enabled _ _

/-- At each stage the greedy choice has no larger priority than any currently
enabled candidate. -/
theorem greedyChoice_min (S : System d Label) (initial : S.State)
    (hnever : ∀ n, ¬S.Terminal (S.greedyState initial n)) (n : ℕ)
    (candidate : S.Candidate)
    (henabled : candidate.Enabled S (S.greedyState initial n)) :
    S.candidateCode (S.greedyChoice initial hnever n) ≤
      S.candidateCode candidate := by
  unfold greedyChoice
  exact S.selectedCandidate_min _ _ candidate henabled

/-- The choice made at a stage occupies its advertised cell at the next
stage. -/
theorem greedyChoice_placed_next (S : System d Label) (initial : S.State)
    (hnever : ∀ n, ¬S.Terminal (S.greedyState initial n)) (n : ℕ) :
    (S.greedyState initial (n + 1)).1
        (S.greedyChoice initial hnever n).1 =
      some (S.greedyChoice initial hnever n).2.1 := by
  have henabled :=
    S.enabledCandidate_greedyState_of_never_terminal initial hnever n
  rw [S.greedyState_succ, S.greedyAdvance_of_enabled _ henabled,
    S.attachState_val]
  exact Configuration.place_same _ _ _

/-- Immutable occupancy prevents a candidate from being chosen at two
different stages. -/
theorem greedyChoice_ne_of_lt (S : System d Label) (initial : S.State)
    (hnever : ∀ n, ¬S.Terminal (S.greedyState initial n))
    {m n : ℕ} (hmn : m < n) :
    S.greedyChoice initial hnever m ≠
      S.greedyChoice initial hnever n := by
  intro heq
  let run := S.greedyOmega initial hnever
  have hmono : Configuration.IsSubconfiguration
      (S.greedyState initial (m + 1)).1
      (S.greedyState initial n).1 := by
    exact (run.toOmegaChain S).mono (Nat.succ_le_iff.mpr hmn)
  have hpersist := hmono _ _
    (S.greedyChoice_placed_next initial hnever m)
  have hvacant := (S.greedyChoice_enabled initial hnever n).2.1
  have hposition : (S.greedyChoice initial hnever m).1 =
      (S.greedyChoice initial hnever n).1 :=
    congrArg (fun candidate : S.Candidate => candidate.1) heq
  have htile : (S.greedyChoice initial hnever m).2.1 =
      (S.greedyChoice initial hnever n).2.1 :=
    congrArg (fun candidate : S.Candidate => candidate.2.1) heq
  rw [hposition, htile] at hpersist
  rw [hvacant] at hpersist
  contradiction

/-- If the greedy construction runs forever, its pointwise-union result is
terminal.  The proof is the precise replacement for the visual fairness
intuition: finite attachment locality makes a limit-enabled candidate
eventually enabled, and injective priorities leave only finitely many smaller
candidates that could precede it. -/
theorem greedyOmega_limit_terminal (S : System d Label) (initial : S.State)
    (hnever : ∀ n, ¬S.Terminal (S.greedyState initial n)) :
    S.Terminal ((S.greedyOmega initial hnever).limitState S) := by
  apply (S.terminal_iff_no_canAttach _).mpr
  intro p tile hattach
  let run := S.greedyOmega initial hnever
  rcases run.canAttach_eventually_of_limit S hattach with ⟨N, hN⟩
  let fixed : S.Candidate := ⟨p, ⟨tile, hattach.1⟩⟩
  let k := S.candidateCode fixed
  have hfixedEnabled : ∀ n, N ≤ n →
      fixed.Enabled S (S.greedyState initial n) := by
    intro n hn
    change S.CanAttach (S.greedyState initial n) p tile
    exact hN n hn
  have hbound (i : Fin (k + 2)) :
      S.candidateCode
          (S.greedyChoice initial hnever (N + i.1)) < k + 1 := by
    apply Nat.lt_succ_iff.mpr
    change S.candidateCode
        (S.greedyChoice initial hnever (N + i.1)) ≤
      S.candidateCode fixed
    exact S.greedyChoice_min initial hnever (N + i.1) fixed
      (hfixedEnabled (N + i.1) (Nat.le_add_right N i.1))
  let f : Fin (k + 2) → Fin (k + 1) := fun i =>
    ⟨S.candidateCode (S.greedyChoice initial hnever (N + i.1)),
      hbound i⟩
  have hfInjective : Function.Injective f := by
    intro i j hij
    have hcode : S.candidateCode
          (S.greedyChoice initial hnever (N + i.1)) =
        S.candidateCode
          (S.greedyChoice initial hnever (N + j.1)) := by
      exact congrArg Fin.val hij
    have hchoice : S.greedyChoice initial hnever (N + i.1) =
        S.greedyChoice initial hnever (N + j.1) :=
      S.candidateCode_injective hcode
    have hleIJ : N + i.1 ≤ N + j.1 := by
      by_contra hnot
      have hlt : N + j.1 < N + i.1 := Nat.lt_of_not_ge hnot
      exact (S.greedyChoice_ne_of_lt initial hnever hlt) hchoice.symm
    have hleJI : N + j.1 ≤ N + i.1 := by
      by_contra hnot
      have hlt : N + i.1 < N + j.1 := Nat.lt_of_not_ge hnot
      exact (S.greedyChoice_ne_of_lt initial hnever hlt) hchoice
    have hvalues : i.1 = j.1 :=
      Nat.add_left_cancel (Nat.le_antisymm hleIJ hleJI)
    exact Fin.ext hvalues
  have hcard := Fintype.card_le_of_injective f hfInjective
  simp only [Fintype.card_fin] at hcard
  exact (Nat.not_succ_le_self (k + 1)) hcard

/-- The nonterminating branch supplies an omega-produced terminal extension. -/
theorem omega_terminalExtension_of_never (S : System d Label)
    (initial : S.State)
    (hnever : ∀ n, ¬S.Terminal (S.greedyState initial n)) :
    ∃ finish : S.State,
      S.OmegaProduces initial finish ∧ S.Terminal finish := by
  let run := S.greedyOmega initial hnever
  refine ⟨run.limitState S, ⟨run, rfl⟩, ?_⟩
  exact S.greedyOmega_limit_terminal initial hnever

/-- Every legal aTAM state has a finite-or-omega terminal extension.  No
fairness assumption is added to the model; the theorem constructs a fair
greedy schedule from countability and finite attachment locality. -/
theorem exists_terminalExtension (S : System d Label) (initial : S.State) :
    ∃ finish : S.State,
      S.Produces initial finish ∧ S.Terminal finish := by
  classical
  by_cases hexists : ∃ n, S.Terminal (S.greedyState initial n)
  · rcases S.finite_terminalExtension_of_exists initial hexists with
      ⟨finish, hproduce, hterminal⟩
    exact ⟨finish, hproduce.toProduces S, hterminal⟩
  · have hnever : ∀ n, ¬S.Terminal (S.greedyState initial n) := by
      intro n hterminal
      exact hexists ⟨n, hterminal⟩
    rcases S.omega_terminalExtension_of_never initial hnever with
      ⟨finish, hproduce, hterminal⟩
    exact ⟨finish, hproduce.toProduces S, hterminal⟩

end System
end ATAM
end Tile


