-- Prove2me | Theorems.hex_e3.hex_3e.Thm_JSA2020_milestone5_kernel_trace_replays
-- name    : JSA2020.milestone5_kernel_trace_replays
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-11-28T10:48:54.690536+00:00
-- url     : https://prove2.me/theorems/e33eacb9-4533-47c4-bc97-0d5fc8f0d5a0
-- title:
--   Replay of JSA Figs. 28–29 wakeup trace and Fig. 32 Linux `4.19-rt` timer-IRQ mutex trace
-- statement:
--   Replays the two published kernel violation excerpts from JSA 2020 §§5.2.2–5.2.3 against both the seven-automaton subsystem product $\mathcal{M}$ (`publishedSyncModel`) and the compiled $18 \times 32$ SEFM 2019 table-driven monitor $M$ (`syncMonitor`):
--
--   1. **§5.2.2 Figures 28–29 wakeup trace (`figure29Trace` $= [\mathsf{disable}, \mathsf{enable}, \mathsf{waking}]$):** The length-$2$ prefix returns $\mathcal{M}$ to $q_0$, the full $3$-event trace is undefined in $\mathcal{M}$, `s02` has no transition on `waking` from `enabled`, and
--
--   $$M(\mathsf{figure29Trace}) = \mathrm{error}\bigl(2, \eta_Q(\mathsf{enabled}, \mathsf{noIRQ}, \mathsf{thread}), \eta_\Sigma(\mathsf{notify}(\mathsf{waking}))\bigr).$$
--
--   2. **§5.2.3 Linux `4.19-rt` Figure 32 watchdog timer-IRQ trace (`figure32Trace` $= [\mathsf{disable}, \mathsf{localEnable}, \mathsf{hwDisable}, \mathsf{mutex\_lock}]$):** The software-masked starting state $\iota(\mathsf{enabled}, \mathsf{masked}, \mathsf{thread})$ is reached from $q_0$ by the setup event $[\mathsf{localDisable}]$; from that state, the $3$-event prefix reaches $\iota(\mathsf{disabled}, \mathsf{handling}, \mathsf{thread})$ while the $4$-event trace fails on `mutex_lock` at zero-based index $3$ of the published excerpt; both `s12` and `s22` reject `mutex_lock` in state $\mathsf{true}$; and on `figure32RootedTrace` $= [\mathsf{localDisable}] \mathbin{++} \mathsf{figure32Trace}$,
--
--   $$M(\mathsf{figure32RootedTrace}) = \mathrm{error}\bigl(4, \eta_Q(\mathsf{disabled}, \mathsf{handling}, \mathsf{thread}), \eta_\Sigma(\mathsf{lock}(\mathsf{mutex}, \mathsf{lock}))\bigr),$$
--
--   where index $4$ includes the prepended `local_irq_disable` setup event from $q_0$.
--
--   This checks concrete end-to-end diagnostics on both published kernel trace excerpts (the §5.2.2 wakeup excerpt and the §5.2.3 Linux `4.19-rt` timer-IRQ excerpt).
-- source:
--   D. B. de Oliveira, R. S. de Oliveira, and T. Cucinotta, JSA 107 (2020), §§5.2.2–5.2.3, Figs. 28–29 & 32, pp. 29–31. https://retis.santannapisa.it/~tommaso/publications/Elsevier-JSA-2020.pdf#page=29 · https://github.com/kmehltretter82/linux-rv-lean/blob/5dc862ba2db754886673b00feb1d76c0ed41ae7b/LinuxRV/ThreadSync.lean#L642-L660

import Definitions.hex_0a.hex_b4.Def_JSA2020_SyncModel
open RamadgeWonham.Shared CassandrasLafortune

namespace JSA2020
theorem milestone5_kernel_trace_replays :
    (publishedSyncModel.run (figure29Trace.take 2) = some publishedSyncModel.q0 ∧
      publishedSyncModel.run figure29Trace = none ∧
      s02.δ (.notify .waking) .enabled = none ∧
      syncMonitor figure29Trace =
        .error (2, coreStateEnum (.enabled, .noIRQ, .thread),
          syncEventEnum (.notify .waking))) ∧
    (publishedSyncModel.run [.irq .localDisable] =
        some (embedCore (.enabled, .masked, .thread)) ∧
      publishedSyncModel.runFrom (embedCore (.enabled, .masked, .thread))
        (figure32Trace.take 3) = some (embedCore (.disabled, .handling, .thread)) ∧
      publishedSyncModel.runFrom (embedCore (.enabled, .masked, .thread))
        figure32Trace = none ∧
      s12.δ (.inr (.lock .mutex .lock)) true = none ∧
      s22.δ (.inr (.lock .mutex .lock)) true = none ∧
      syncMonitor figure32RootedTrace =
        .error (4, coreStateEnum (.disabled, .handling, .thread),
          syncEventEnum (.lock .mutex .lock))) := by sorry
end JSA2020
