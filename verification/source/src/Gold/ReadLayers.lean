import Gold.Recovery

namespace Gold.ReadLayers
open Recovery

def unwrap {α : Type} (r : Except String α) : IO α :=
  match r with
  | .ok v => pure v
  | .error msg => throw (IO.userError msg)

def readMaps (path : String) : IO (List Transport.Map) := do
  let raw ← IO.FS.readBinFile path
  unless raw.size == 1600 && raw.data.all (· < 160) do throw (IO.userError "bad maps")
  return (List.range 10).map fun i x => ⟨raw[160*i+x.val]!.toNat%160,by omega⟩

def load (archive dir : String) : IO (Catalogue × List Transport.Map × List Layer) := do
  let txt ← IO.FS.readFile "data/catalogue160.txt"
  let d ← unwrap (readCatalogue (← IO.FS.readBinFile archive) txt)
  let d ← unwrap (physical d false)
  let gs ← readMaps (dir++"/rotations.bin")
  let mut layers : Array Layer := #[]
  for i in [2:8] do
    let copy ← unwrap (readCatalogue (← IO.FS.readBinFile s!"{dir}/table-{i}") txt)
    unless copy.mates == d.mates do throw (IO.userError "rank mismatch")
    let addr ← IO.FS.readBinFile s!"{dir}/addr-{i}"
    let tape ← IO.FS.readBinFile s!"{dir}/tape-{i}"
    layers := layers.push ⟨copy.stars,addr,tape⟩
  return (d,gs,layers.toList)

end Gold.ReadLayers
