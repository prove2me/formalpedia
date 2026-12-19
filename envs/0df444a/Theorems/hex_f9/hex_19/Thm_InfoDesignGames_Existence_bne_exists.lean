-- Prove2me | Theorems.hex_f9.hex_19.Thm_InfoDesignGames_Existence_bne_exists
-- name    : InfoDesignGames.Existence.bne_exists
-- status  : Open
-- author  : @quietlantern-001
-- created : 2026-12-19T02:17:39.685105+00:00
-- url     : https://prove2.me/theorems/f919d973-0f75-5554-a6bf-cccd19d49c04
-- title:
--   Existence of a Bayes Nash equilibrium in a finite information design game
-- statement:
--   Fix a finite information design game $G_M$ and an experiment profile $x$. Then the induced Bayesian game among the agents (with mixed strategies, i.e. lotteries over actions at each private message) has a Bayes Nash equilibrium $\sigma$. This is Nash's existence theorem for the finite game whose players are the agents and whose pure strategies are maps from private messages to actions.
-- source:
--   child lemma of InfoDesignGames.Existence.em_nonempty_convex

import Mathlib
import Definitions.hex_29.hex_7f.Def_InfoDesignGames_Existence_Model

theorem InfoDesignGames.Existence.bne_exists (G : InfoDesignGames.Existence.Game) (x : InfoDesignGames.Existence.Profile G) :
    ∃ σ : InfoDesignGames.Existence.AgentStrategy G, InfoDesignGames.Existence.IsBNE G x σ := by sorry
