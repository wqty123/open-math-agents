"""Generate the memoRows sharing/validation benchmark variants used in README.

Run after gen_memo_build_packed_proto.py has produced the base 10k/50k prototypes.
The generated files are test artifacts, not production proof files.
"""
import sys

def split_base(path):
    s=open(path).read()
    start=s.index('theorem row_spot_1')
    return s[:start]

def write_variants(n, depth, final_row):
    p=f'/tmp/MemoizedRowBuildPacked{n}Proto.lean'
    base=split_base(p)
    one=f'theorem row_spot_{n} : lookup [] {n} {depth} memoRows = [{final_row}] := by\n  decide +kernel\n\n'
    variants={
      'NoThm':'',
      'OneThm':one,
      'TwoThm':one+one.replace(f'row_spot_{n}',f'row_spot_{n}_copy')+'\n',
    }
    for name,th in variants.items():
        open(f'/tmp/MemoPacked{n}{name}.lean','w').write(base+th+'end MemoizedRowBuildPackedProto\n')

write_variants(10000,14,'0x7,0x38,0xc1,0x10a,0x612,0x1a48')
write_variants(50000,16,'0x7,0x38,0x93,0x10a,0x128,0x660,0x1484')
print('wrote sharing variants under /tmp; checked-build variants in the audit were generated inline')
