"""Check the two completed streams against each other and the result tables."""
from pathlib import Path
import json
from check import require, validate, selftest

def closed_rows(rows,lo,hi):
    current=lo
    for row in rows:
        require(current<=hi and type(row)==list and len(row)>=2,'extra or empty row')
        require(all(type(i)==int for i in row[1:]),'non-integer')
        require(row[1]==current,'out of order or incomplete')
        require((row[0],len(row)) in [('count',3),('case',5)],'bad row')
        if row[0]=='count':
            current+=1
    require(current==hi+1,'last count missing')
    return ''.join(' '.join(map(str,row))+'\n' for row in rows)

def main():
    selftest()
    for bad in ([['case',3,1,1,6]], [['count',3]], [['count',4,18]], [['count',3,8]]*2):
        try: closed_rows(bad,3,3)
        except ValueError: continue
        raise ValueError('accepted damaged records')
    records=json.loads(Path('inputs.json').read_text())
    require(set(records)=={'1-20','190-190','201-201','202-209'},'wrong range set')
    for key,methods in records.items():
        lo,hi=map(int,key.split('-'))
        require(set(methods)=={'search','recount'},'wrong method set')
        expected=json.loads(Path(key+'.json').read_text())
        for method,rows in methods.items():
            obj=validate(closed_rows(rows,lo,hi),list(range(lo,hi+1)))
            require(obj==expected,(key,method,'certificate mismatch'))
        print(key, 'both counts and cases agree',sum(v for k,v in expected['counts']), 'candidates',len(expected['hits']),'pairs')

if __name__=='__main__':main()
