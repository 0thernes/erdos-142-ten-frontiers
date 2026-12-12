module

public import TenFrontiers.CapSetLiftingAndTransfer

@[expose] public section

/-!
Five normalized spectral enclosures for the 32-step construction.
The Python verifier computes the entries and checks their decimal transcription.
This file proves the finite Perron comparisons from those entries.
-/
namespace Capacity32
open TenFrontiers.CapSetTransfer

abbrev Packet := Mat2 × Mat2 × Mat2
def scale : Nat := 10 ^ 20

def packets : List Packet := [
  -- Normalized by (2.229315)^1144
  (⟨40017035930353647665, 63289273059761841711, 37921703964567479365, 60028473303472117189⟩,
   ⟨37530192606437336609, 59367558542683155450, 35532266334717203729, 56256726752072366053⟩,
   ⟨39786525286628193773, 62923083491461891432, 37707948851236907069, 59688588325303230418⟩),
  -- Normalized by (2.22965637)^1144
  (⟨39977542665857412889, 63206156347244367266, 37943933602215890794, 60044301140880749358⟩,
   ⟨37492210485100469759, 59288110438235890767, 35552187279142963813, 56270132006899168718⟩,
   ⟨39747344948571458470, 62840581076827297633, 37730137100581801870, 59704457760779388722⟩),
  -- Normalized by (2.2296568634)^1144
  (⟨39977297661567175865, 63205739605870013464, 37943785972442269526, 60044039986974963606⟩,
   ⟨37491979371503598120, 59287717423494497202, 35552047664138961871, 56269885237881489318⟩,
   ⟨39747101477072608405, 62840166936351038041, 37729990422459173179, 59704198272364572181⟩),
  -- Normalized by (2.22965686416)^1144
  (⟨39977296345228376263, 63205737482223816416, 37943784845780279248, 60044038164293050625⟩,
   ⟨37491978135061489397, 59287715428445308062, 35552046606629024191, 56269883526832560133⟩,
   ⟨39747100168489856905, 62840164825263058084, 37729989302318577784, 59704196460269640519⟩),
  -- Normalized by (2.22965686417)^1144
  (⟨39977296162081321920, 63205737192595533069, 37943784672138072349, 60044037889452197838⟩,
   ⟨37491977963297384579, 59287715156765933305, 35552046443929263205, 56269883269262711958⟩,
   ⟨39747099986397665879, 62840164537310364994, 37729989129655029817, 59704196186984768432⟩)
]

def good (p : Packet) : Bool :=
  let m := p.1
  let j := scale + 1
  let small := fun (q : Mat2) =>
    decide (q.a < scale ∧ q.d < scale ∧ 0 < q.b ∧
      q.b * q.c < (scale - q.a) * (scale - q.d))
  decide (m.a < j ∧ 0 < m.b ∧ (j - m.a) * (j - m.d) ≤ m.b * m.c) &&
    small p.2.1 && small p.2.2

theorem checked : packets.length = 5 ∧ packets.all good = true := by decide

def Main (m : Mat2) : Prop :=
  ∃ v : Nat × Nat, 0 < v.1 ∧ 0 < v.2 ∧ ∀ k : Nat,
    (scale + 1)^k * v.1 ≤ (mvPow m k v).1 ∧ (scale + 1)^k * v.2 ≤ (mvPow m k v).2

def Tail (q : Mat2) : Prop :=
  ∃ v : Nat × Nat, 0 < v.1 ∧ 0 < v.2 ∧ ∀ k : Nat, 1 ≤ k →
    (mvPow q k v).1 < scale^k * v.1 ∧ (mvPow q k v).2 < scale^k * v.2

theorem separation (p : Packet) (hp : p ∈ packets) :
    Main p.1 ∧ Tail p.2.1 ∧ Tail p.2.2 := by
  have h := List.all_eq_true.mp checked.2 p hp
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨a, b, c⟩, ⟨d, e, f, g⟩⟩, ⟨i, j, k, l⟩⟩ := h
  exact ⟨⟨_, perron_2x2_lower_all_powers _ _ a b c⟩,
         ⟨_, perron_2x2_upper_all_powers _ _ d e f g⟩,
         ⟨_, perron_2x2_upper_all_powers _ _ i j k l⟩⟩

theorem endpoint :
    222965686417 > 222964960590 ∧
    222965686417 - 222964960590 = 725827 ∧
    32 * (5*7 + 1) - 7 - 1 = 1144 := by decide
end Capacity32

#print axioms Capacity32.checked
#print axioms Capacity32.separation
#print axioms Capacity32.endpoint
