# Case Study: Incremental PSI-CA (I-PSI-CA) Proof Audit

This benchmark motivates ProofOven's **Model Adequacy Checker** and **Lean 4 Certifying Core**.

## Why the Paper Was Rejected (High-Level)

- **Fig. 2** defines a **reactive, multi-round, stateful** two-party functionality ($\mathcal{F}_{\text{I-PSI-CA}}$) with persistent state $(\gamma, \vec{a})$ across $\delta$ adaptive rounds.
- **Appendix A.1 (Fig. 11)** and **Appendix A.2.1 (Fig. 12)** only formalize **single-round** indistinguishability games.
- **Appendix A.2.2 (Prop. A.4)** informally cites single-round Prop. A.3 to cover $\delta$ rounds instead of proving a **multi-round simulation-based (real vs. ideal)** theorem against $\mathcal{F}_{\text{I-PSI-CA}}$.
- Single-round IND games miss adaptive cross-round state manipulation and fail to establish **joint** privacy + correctness + input independence.

## Concrete Mechanical Bugs in Appendix A (Even Under the Paper's Own Games)

1. **Invalid "1/4 guessing" reductions (Prop. A.2 & Prop. A.3):**
   Reduction `B1` guesses $u, v \xleftarrow{\$} \{0,1\}$ and *always* continues invoking $A_2$/$A_3$, then claims $\text{Adv}(\mathsf{B}_1) = \frac{1}{4}\text{Adv}(\mathcal{A})$. On the $3/4$ of runs where the guess is wrong, the adversary still receives a ciphertext and outputs a bit with arbitrary bias—the wrong-guess terms do **not** cancel in $\Pr[\mathsf{B}_1=1 \mid b=1] - \Pr[\mathsf{B}_1=1 \mid b=0]$.
2. **Protocol-to-experiment mismatches:**
   - In Prop. A.2, `Expt^{S-b}` aborts if $u_0 \neq u_1$ or $v_0 \neq v_1$, which `B1` cannot check and never enforces.
   - In Prop. A.3, `Expt^{L-b}` invokes `zkpVfy`, but `B1` never calls `zkpVfy`.
   - In Fig. 11b (I-PSI-CA-BF), `u_{\hat{b}}` omits the random oracle weights $H(\beta, j')$ present in Fig. 6.
3. **Dropped advantage term (Prop. A.4):**
   The proof invokes IND-CPA (Prop. A.3) to argue guesses are blind across $\delta$ rounds, yet the theorem statement only reports $\delta \cdot \text{Adv}^{\text{snd}}_\Pi$, dropping the IND-CPA term.
4. **Under-specified ZKP primitive (Def. 3):**
   Def. 3 only states *soundness*, whereas a simulation proof against malicious $L$ requires **knowledge soundness (extractability)** so the simulator can extract $\beta$ and submit it to $\mathcal{F}_{\text{I-PSI-CA}}$.

## How ProofOven Catches Both Classes Automatically

- **Layer 1 (Adequacy Checker):** Inspects $\mathcal{F}_{\text{I-PSI-CA}}$ (persistent state + repeated calls) and refuses single-round IND games—auto-generating the multi-round simulation theorem $\exists \mathsf{Sim}.\;\mathsf{Real}(\Pi, \mathcal{A}) \approx_\epsilon \mathsf{Ideal}(\mathcal{F}, \mathsf{Sim}(\mathcal{A}))$. Enforces exact code reuse between $\Pi$ and the experiment (preventing omitted `zkpVfy` / $H(\beta,j)$) and requires `KnowledgeSoundness` (`Extract`) by type whenever $\mathsf{Sim}_L$ needs $\beta$.
- **Layer 2 (Bound Algebra & Lean 4 Core):** Tracks every hop's concrete bound $\varepsilon_i$ via triangle inequality and $\delta$-round hybrid lifting, rejecting both the broken `1/4` reduction and any silently dropped IND-CPA term.
