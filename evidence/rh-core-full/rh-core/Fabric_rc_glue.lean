import Mathlib

namespace RCG

/-- Zero-free closed rectangle [a,b] x [c,d] (in Re, Im). -/
def ZF (a b c d : ℝ) : Prop :=
  ∀ s : ℂ, a ≤ s.re → s.re ≤ b → c ≤ s.im → s.im ≤ d → riemannZeta s ≠ 0

/-- A property P of (σ,τ) holds on the closed rectangle. -/
def Box (P : ℝ → ℝ → Prop) (a b c d : ℝ) : Prop :=
  ∀ σ τ, a ≤ σ → σ ≤ b → c ≤ τ → τ ≤ d → P σ τ

theorem Box.glue_re {P : ℝ → ℝ → Prop} {a m b c d : ℝ}
    (h1 : Box P a m c d) (h2 : Box P m b c d) : Box P a b c d := by
  intro σ τ ha hb hc hd
  rcases le_total σ m with h | h
  · exact h1 σ τ ha h hc hd
  · exact h2 σ τ h hb hc hd

theorem Box.glue_im {P : ℝ → ℝ → Prop} {a b c m d : ℝ}
    (h1 : Box P a b c m) (h2 : Box P a b m d) : Box P a b c d := by
  intro σ τ ha hb hc hd
  rcases le_total τ m with h | h
  · exact h1 σ τ ha hb hc h
  · exact h2 σ τ ha hb h hd

theorem Box.mono {P : ℝ → ℝ → Prop} {a b c d a' b' c' d' : ℝ} (h : Box P a b c d)
    (ha : a ≤ a') (hb : b' ≤ b) (hc : c ≤ c') (hd : d' ≤ d) : Box P a' b' c' d' :=
  fun σ τ h1 h2 h3 h4 => h σ τ (ha.trans h1) (h2.trans hb) (hc.trans h3) (h4.trans hd)

/-- Breakpoint chains: consecutive certified bands. -/
def ChainIm (P : ℝ → ℝ → Prop) (a b : ℝ) : ℝ → List ℝ → Prop
  | _, [] => True
  | y, z :: zs => Box P a b y z ∧ ChainIm P a b z zs

def lastOf : ℝ → List ℝ → ℝ
  | y, [] => y
  | _, z :: zs => lastOf z zs

theorem Box.glue_im_chain {P : ℝ → ℝ → Prop} {a b : ℝ} :
    ∀ (zs : List ℝ) (y z : ℝ), ChainIm P a b y (z :: zs) → Box P a b y (lastOf z zs) := by
  intro zs
  induction zs with
  | nil => intro y z h; exact h.1
  | cons w ws ih =>
    intro y z h
    exact Box.glue_im h.1 (ih z w h.2)

def ChainRe (P : ℝ → ℝ → Prop) (c d : ℝ) : ℝ → List ℝ → Prop
  | _, [] => True
  | x, z :: zs => Box P x z c d ∧ ChainRe P c d z zs

theorem Box.glue_re_chain {P : ℝ → ℝ → Prop} {c d : ℝ} :
    ∀ (zs : List ℝ) (x z : ℝ), ChainRe P c d x (z :: zs) → Box P x (lastOf z zs) c d := by
  intro zs
  induction zs with
  | nil => intro x z h; exact h.1
  | cons w ws ih =>
    intro x z h
    exact Box.glue_re h.1 (ih z w h.2)

theorem ZF_of_box {P : ℝ → ℝ → Prop} (hP : ∀ s : ℂ, P s.re s.im → riemannZeta s ≠ 0)
    {a b c d : ℝ} (h : Box P a b c d) : ZF a b c d :=
  fun s h1 h2 h3 h4 => hP s (h s.re s.im h1 h2 h3 h4)

theorem ZF.glue_re {a m b c d : ℝ} (h1 : ZF a m c d) (h2 : ZF m b c d) : ZF a b c d := by
  intro s ha hb hc hd
  rcases le_total s.re m with h | h
  · exact h1 s ha h hc hd
  · exact h2 s h hb hc hd

theorem ZF.glue_im {a b c m d : ℝ} (h1 : ZF a b c m) (h2 : ZF a b m d) : ZF a b c d := by
  intro s ha hb hc hd
  rcases le_total s.im m with h | h
  · exact h1 s ha hb hc h
  · exact h2 s ha hb h hd

theorem ZF.mono {a b c d a' b' c' d' : ℝ} (h : ZF a b c d)
    (ha : a ≤ a') (hb : b' ≤ b) (hc : c ≤ c') (hd : d' ≤ d) : ZF a' b' c' d' :=
  fun s h1 h2 h3 h4 => h s (ha.trans h1) (h2.trans hb) (hc.trans h3) (h4.trans hd)

#print axioms Box.glue_im_chain
#print axioms Box.glue_re_chain
#print axioms ZF.glue_im

end RCG
