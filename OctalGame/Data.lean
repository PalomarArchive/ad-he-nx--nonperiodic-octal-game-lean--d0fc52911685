module

public import OctalGame.Detection

@[expose] public section

/-! The data of §3, which are also in certificate.json. -/

namespace OctalGame.Direct

def m : Nat := 2048
def N : Nat := 512 * m
def B : Nat := 2^52
def L : Nat := 8*N + 1
def D : Nat := B + L
def U : Nat := B / 16

/-- Only indices 1 through N-1 are used for residues. -/
def R (j : Nat) : Nat := j * B + B / 4 + (j-1)*L

theorem scales : P = N*B ∧ N = 2^20 ∧ (N-1)*L < B/500 ∧
    D < R 1 ∧ R (N-1) < P ∧ P < R (N-1) + D := by decide

theorem R_linear {j : Nat} (hj : 0 < j) : R j = R 1 + (j-1)*D := by
  unfold R D L B N m
  omega

structure Register where
  i : Nat
  a : Nat
  b : Nat
  f : Nat
  t : Nat
  deriving DecidableEq, Repr

def reg1 : Register := ⟨1,1346,1417,233,797⟩
def reg2 : Register := ⟨2,1721,1871,352,995⟩
def reg3 : Register := ⟨3,1860,1173,248,667⟩
def reg6 : Register := ⟨6,2012,1191,297,519⟩
def registers := [reg1, reg2, reg3, reg6]

/-- One row of the copy data in table (3), together with the entry (p, q) of
equation (2). The field `second` is true for the rows Gᵢ. -/
structure Side where
  dst : Register
  second : Bool
  p : Register
  q : Register
  x : Nat
  u : Nat
  y : Nat
  v : Nat
  deriving DecidableEq, Repr

def sides : List Side :=
  [⟨reg1, false, reg2, reg2, 5138, 92, 4867, 1310⟩,
   ⟨reg1, true,  reg1, reg3, 5359, 956, 4493, 1589⟩,
   ⟨reg2, false, reg6, reg2, 4302, 22, 5640, 1711⟩,
   ⟨reg2, true,  reg1, reg1, 6006, 201, 5668, 1926⟩,
   ⟨reg3, false, reg6, reg6, 5160, 489, 4693, 1709⟩,
   ⟨reg3, true,  reg1, reg2, 5017, 452, 5883, 1361⟩,
   ⟨reg6, false, reg3, reg3, 4192, 534, 5503, 1482⟩,
   ⟨reg6, true,  reg1, reg2, 5845, 431, 5321, 1288⟩]

def Side.residue (s : Side) := if s.second then s.dst.b else s.dst.a
def masks : List Nat := [0,2047,682,1365,1570,477,1914,133]

abbrev Mark := Nat × Nat

def controls : List Mark :=
  masks.zipIdx.map fun (w, i) => ((256 + 16*i)*m + w%2, 4*m + w)

def live : List Mark :=
  registers.flatMap (fun s => [(s.a,s.f),(s.b,s.f),(s.b,s.t)]) ++
  sides.flatMap (fun s => [(s.x,s.u),(s.y,s.v)]) ++ controls

def small : List Mark := (0,0) :: live

def residues : List Nat :=
  registers.flatMap (fun s => [s.a,s.b]) ++
  sides.flatMap (fun s => [s.x,s.y]) ++ controls.map Prod.fst

/-- The requests (r, h) for an additional removal in Lemma 2. -/
def Request (r h : Nat) : Prop :=
  (∃ v, (r,v) ∈ live ∧ h < v) ∧ (r,h) ∉ live

theorem table_shapes :
    residues.length = 32 ∧ residues.Nodup ∧ live.length = 36 ∧
    (∀ x ∈ live, 0 < x.1 ∧ x.1 < N ∧ 0 < x.2 ∧ x.2 < N) ∧
    (∀ s ∈ sides, s.u ^^^ s.v = s.residue) ∧
    (∀ s ∈ registers, 0 < s.f ∧ s.f < s.t ∧ s.t < m ∧ s.t % 2 = s.b % 2) := by
  decide +kernel

/-- The number of requests: f at a residue aᵢ, t - 1 at a residue bᵢ, where f is
left out, and as many as the label at each of the other residues. -/
def requestCount :=
  (registers.map fun s => s.f + (s.t - 1)).sum +
  (sides.map fun s => s.u + s.v).sum + (controls.map Prod.snd).sum

theorem request_count : requestCount = 93381 := by decide +kernel

end OctalGame.Direct
